                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_4 BuildTree6u_6 BuildTree6u_8.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_10 () := KReplay.lz_vm "#%7tC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arr!sz\4D17b3D6U=BuildTree6u_12CI!tul>!t$+M!u+$bt_upd!xF>Z02!uFr44LOC2!wa25Logic2eq!w{/!t[6!wwt7arr_len!s~l9!v{+5tsize!v\r83GCR!v[83and00C9!t=Z2E17BitsLib2BR!u+e6Segs6u8s6u_segs!sxe:TreesRod6uAtrees_rod_clear6u!un_6MemRel9!s7$_out!}xtGB!tnf6mappedC56Stdlib6ZArith6BinInt1Z3sub!|e:x00I8!tOZ6CatSim6msteps00C!so[8PropExec4mkstK!#7eC!#8z,!uC-4True01!z_l7s6u_romC=!swc>!xb003FXG4Walk6PhaseI5HREGS!#6i?1!tS~!tS%3GI9!zI_=GenCodesModel2NC!#<Q;4bool!#4>`9SymEx2Tac6reg_in!}Ns5CLOBIK!u9A2!{Wfget!#>Ur49LOC2_keep!v5s3LOC!#4^e4cell!#4\<add!w@<3nat!#D5-!sE71!t%=pow!u6_<!v++Lib7dsc_off!#>_k<DeflateState8sd_elems!#?fu4toff!#>Nf3BRH!w3<2le!t2_8DSLayout8dsl_SIZE!sth=p_pending_buf!#;\8or!#4M`!{M&;sub_franges!w4g6BR_out!u}h;dsl_scalars!swh:dsl_array!zpw9tree_len!t{i9dsl!xu$AC!#GW7notK!#P0B2!#3Ok9BRT_cells!z3f5!so%!#L{vget!ujl8BRT_descI!#6<w7!yF$id!#O}m!zK,:toff_!#O&$!#9`;mu!#;$<2l!}{a!#L]&3SDA!#MTo3R6uK!wW~id!#I292eq01!tH~_id02!t-~_id03!#3R78eq_ind_r!x`h;sdesc_!~Ba!xh79trod_ok!#S6`!zX-TP!soiEXP!#B?x=sd_extra_base!t2}max_length!~n<6modulo!#H|r9toff_mod4!t$s;elems_rang!#]]r1;tsize!#Fza!t&;!#I%%_val!w4tSDA!v0y9STP!t$&!|ag@!#[t$_rod_apart!zV<>pow_pos_nonnegI!#Yl<0!sj<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&!#T-<list01I!sw5:ZM!s1';!tX%!vE$!#l`=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Us<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#\<A1!sxA=!sx0C!zN<4find!vDE!vgF7!#3tg5tr_lo!sqlhi!sqh8tr_sdesc!u}E4!t?_:!#c/$Expr2zw!#C8jApi6u:call_frame!yp,5Lists7ListDef6Forall02I!#Pf^!u9%8sideco!#sPb!st+c_deno!#Lv_!#g++3mkEC!#aJ;app!#9@A2!tUi6NoVal!#@Ds3stF!vFjF0'K!xzo5K!|'i4e!#7a$!sto>!stp1!vVp3!stf6region!thr1K!$1m?5Instr;branch_!uB&!sXS2C<!|0c!#t|:8pb_read2!#CV?!#?TI5!sMI!#@mE5!#s1d3rdn!#bsC1!$6s:?!s<26BvBase=bytes_le_to_Z!#;0jed!wD@3!#B`E6!#d9e<cell!x|$_a!#LS<6of_n!sF>9mod_smallK!#C#?!#K5/2!yPD5Psatz06!sOK4!y{>3Pol!$;G>1Z!w:8!t68!u0L5!sOK7!vVN1!#@YB1!#?ce9scs!#?dn=!tj%_of_rev!#cf73and!#7O`!#:/33!u3i7pins_ok!#Pd<prod00I!u2o0K!t<A1!#CS+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#l%<;le_preorder!v4<:comparison!uD>!sL/2!#6\jvv!xhi8vb_goals!u[<3nat!#pPm;LmatchModel8pb!#]id7TreeMem8hv!#_`a!ty@wb!#`fw6A!#hM$view_bound'!#JXr8stree_dl!z:j3vf1!z;jf!z;&!#4tirg!su$I!#G}l!#REf7flat_ok!#QR<snd!t6f6sok!t5@fst!#DHJ>Riscv!sE+8store_ok!woi>symex_!s{+!#>Y4;Zify!#83+w_iff_rev!#hL2Peano2le!#d^7!sk/5mkre!#|{34Znat5Nat2Z6inj_leC!$Df?;bv_unsigned!t?B7!u+&!sMB9and_morph!#y/8!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#Gr<to_na!#B5i8!~2&!#3%i;!z8&ound!#Q6|4stC9!#T?e9sym_state!#Deq8!stp9!stp<!#7efsentry00K!srm1I!x?p!#9Pf3run!{~j!uZ$!ti%!#97;6!$$P$!$_$=N00!#6?@5bv_eq!#<Cfregs!#:/a!xO+_reg!#?jjchanged!stjsr_pi!$@>`!u\&5sr_i!#?Mginv!w?i4s_pc!snf9mem!#Tyd!vF+_log!#`8[7CatExec6wbytes!#_pRZ_to_le_!sc%!#6Uh6szwrap!#?F79eq_rect_r!}nA4BvWf!$<c9x!#TX-!#@J-eq_tra!z|h6s!$Dh$!#?Z:4lxo!$p$s6zw_not!$^t~!$^t$NCX!vB_!$I~4other!{&dD!#8>$_!zSl!$Q:&@!$R2,_mono!s{g7BR_eqst!#UUk!$t{1<!$t{$_cong!$BfhB!$m}1_w!s~`7RomRead<wr_ok_w!wue!sw&:!sw%!#KM$!~G66!$Et$!~E`!#ks$@!s7$_out!u5f!sz&A!z'/later!twg!s{/here!|{]StoreOk<!ug%_grows!#3y~haseI:PRE9_write!#PhBeq_iff!t`~!t`%4PRE9!#`Iw2pb!x`_!$nR05gcode!#PI|7eqm_mul!#utE7!$B%75False00!tq}<eqm_add_comm!#}[}eqm_sx16!w3~!u@&!#5+75proj1!zPl!$^B%6wrap16!zOm7NC_spec!sxm8NC!#k\d!#L2+:!$v[$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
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
(*      (      , G02 for              ): E1/SymEx2Tac.symex_cbn_in with the same T1 / T2 and the same hypothesis H : T2,
   without the elaborator's check of T = T2 (24.6 s u of the 80-step walk's sentence). E : T2 = T is eq_refl at T2 placed
   without a check, so the kernel compares T2 with T at Qed in the same order as E1's recast term does (reduced side first);
   H' is then eq_rect_r over the identity on Prop (its elaboration compares T with (fun P => P) T: one beta step). *)
Local Ltac l1_symex_cbn_in H :=
  let T := type of H in
  let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
  let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in T1 in
  let E := fresh "__rcE" in
  let H' := fresh "__rc" in
  assert (E : T2 = T) by exact_no_check (@eq_refl Prop T2);
  assert (H' : T2) by exact (@eq_rect_r Prop T (fun P : Prop => P) H T2 E);
  clear E H; rename H' into H;
  rewrite ?Z.add_0_r in H.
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
              l1_symex_cbn_in Hms; symex_pc_lit_in Hms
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
Lemma pb_read2 : forall m P n (a0 : arr) i a,
  cells s6u_segs m P 2 2 n (arr_get a0) -> 0 <= i < n -> 0 <= arr_get a0 i < 65536 -> a = P + 2 * i ->
  exists bs, rdn s6u_segs m (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb a0 i.
Proof using S.
  intros m P n a0 i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  apply (cells_read_small s6u_segs m P 2 2 n (arr_get a0) i Hc Hi). cbn. lia.
Qed.

(* [comment removed for export] *)
Lemma eqm_add : forall M a a' b b', M <> 0 -> a mod M = a' mod M -> b mod M = b' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using . intros M a a' b b' HM Ha Hb.
  rewrite (Z.add_mod a b M HM), (Z.add_mod a' b' M HM), Ha, Hb. reflexivity. Qed.
Lemma eqm_add_comm : forall M a a' b b', M <> 0 -> a mod M = b' mod M -> b mod M = a' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using . intros M a a' b b' HM Ha Hb. rewrite (Z.add_comm a' b'). apply eqm_add; assumption. Qed.
Lemma eqm_mul : forall M a a' c, M <> 0 -> a mod M = a' mod M -> (a * c) mod M = (a' * c) mod M.
Proof using . intros M a a' c HM Ha.
  rewrite (Z.mul_mod a c M HM), (Z.mul_mod a' c M HM), Ha. reflexivity. Qed.
Lemma eqm_sx16 : forall a a', a mod 2 ^ 16 = a' mod 2 ^ 16 -> szwrap 16 a mod 2 ^ 16 = a' mod 2 ^ 16.
Proof using S. intros a a' Ha. rewrite szwrap_eqm by lia. exact Ha. Qed.

Ltac eqm16 :=
  first [ reflexivity
        | apply eqm_sx16; eqm16
        | apply eqm_mul; [lia | eqm16]
        | apply eqm_add; [lia | solve [eqm16] | solve [eqm16]]
        | apply eqm_add_comm; [lia | solve [eqm16] | solve [eqm16]] ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition VB9 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 16); (39%nat, 65536); (40%nat, 65536); (41%nat, 65536); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64)].

Definition stC9 : cfg :=
  CFG FB6 [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x918)); (addr! (AddrU.f_build_tree + 0x954)); (addr! (AddrU.f_build_tree + 0x96c)); (addr! (AddrU.f_build_tree + 0x980))]
      [AV (EVar 32) 2976 2 4 (ELit 0);
       AV (EAdd (EVar 33) (EShl (EVar 36) 2)) 2 2 1 (EVar 36)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC9 VB9 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC9 VB9 fuel dirs rds pins pv FC DL HP DP BC.
Ltac side_closer ::=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; lazymatch goal with
                  | |- exists bs, rdn _ ?m (zw ?a) 2%nat = Some bs /\ bytes_le_to_Z bs = pb ?a0 ?i =>
                      match goal with H : cells _ m ?P 2 2%nat ?len (arr_get a0) |- _ =>
                        eapply (pb_read2 m P len a0 i a H); [lia | arr_range_auto | lia] end
                  end
            | nf; symex_read_auto
            | nf; vfix; first [symex_read_auto | ag_read]
            | nf; vfix;
              lazymatch goal with
              | |- exists bs, rdn ?sg ?m (zw ?a) ?w = Some bs /\ bytes_le_to_Z bs = arr_get ?tt ?i =>
                  match goal with H : cell sg m ?a' w (arr_get tt i) |- _ =>
                    first [constr_eq a a' | replace a with a' by lia];
                    eapply (cell_read_at sg m a' w _ _ H); rewrite Z.mod_small; [reflexivity | cbn; arr_range_auto] end
              end
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | nf; vfix; zc
            | intros; first [apply (BuildTree6u_6.extra_view_bound' S t) | nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]] ].

Local Ltac regsG HR Hfr := repeat split; reg1 HR Hfr.


Section PhaseI.
Variables (DL HP : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation WI a := (U a DL HP 1 HM DP BC OL SL MC).
Local Abbreviation GCR := (BuildTree6u_8.GCR S sp t).
Local Abbreviation LOC2 := (BuildTree6u_4.LOC2 S sp t MC).
Local Abbreviation LOC2_keep := (BuildTree6u_4.LOC2_keep F mem0 mem S p PBL ds ra sp t HH MC).
Local Abbreviation NNC := (2 ^ 64 - 1 - (SP + 72)).
Hypothesis Hmc : 0 <= MC < E.
Hypothesis RBC : forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.
Hypothesis LBC : arr_len BC = 16.
Hypothesis RDL : forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536.
Hypothesis LDL : arr_len DL = tsize t.
Hypothesis Hlen : forall i, 0 <= i <= MC -> 0 <= arr_get DL i <= 15.

(* [comment removed for export] *)
Definition NCX (m : word -> option byte) (nc : arr) : Prop :=
  forall i, 1 <= i <= 15 -> cell s6u_segs m (SP + 72 + 2 * i) 2 (arr_get nc i).

(* [comment removed for export] *)
Definition GI9 (m1 m : word -> option byte) (a nc : arr) : Prop :=
  CI m1 m (WI a) /\ arr_len a = tsize t /\ NCX m nc /\ arr_len nc = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536).

(* [comment removed for export] *)
Definition IB (R : bvmap 5 word) : Prop :=
  getr R 22 = zw T /\ getr R 2 = zw SP /\ getr R 11 = zw (SP + 72) /\ getr R 12 = zw 16 /\ getr R 13 = zw NNC
  /\ getr R 14 = zw (2 ^ 31 - 1) /\ getr R 15 = zw 1 /\ getr R 29 = zw MC.
Definition IBP : list (Z * expr) :=
  [(22, EVar 33); (2, EVar 34); (11, EAdd (EVar 34) (ELit 72)); (12, ELit 16); (13, EVar 42); (14, ELit 2147483647); (15, ELit 1); (29, EVar 37)].
Definition HREGS (R : bvmap 5 word) (n : Z) : Prop := IB R /\ getr R 10 = zw n.
Definition HP9 : list (Z * expr) := IBP ++ [(10, EVar 36)].
(* [comment removed for export] *)
Definition RREGS (R : bvmap 5 word) (n len code res : Z) : Prop :=
  IB R /\ getr R 10 = zw n /\ getr R 16 = zw (T + n * 4) /\ getr R 6 = zw (len + 1)
  /\ getr R 5 = zw code /\ getr R 17 = zw res.
Definition RP9 : list (Z * expr) :=
  IBP ++ [(10, EVar 36); (16, EAdd (EVar 33) (EShl (EVar 36) 2)); (6, EAdd (EVar 38) (ELit 1)); (5, EVar 39); (17, EVar 40)].
(* [comment removed for export] *)
Definition WREGS (R : bvmap 5 word) (n v : Z) : Prop :=
  IB R /\ getr R 10 = zw n /\ getr R 16 = zw (T + n * 4) /\ getr R 7 = zw v.
Definition WP9 : list (Z * expr) :=
  IBP ++ [(10, EVar 36); (16, EAdd (EVar 33) (EShl (EVar 36) 2)); (7, EVar 41)].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition PRE9 (m : word -> option byte) (k : Z) : Prop :=
  forall i, 1 <= i < k -> cell s6u_segs m (SP + 72 + 2 * i) 2 (arr_get (NC BC) i).

Lemma pb_blc : forall i, 0 <= i < 16 -> pb BC i = arr_get BC i.
Proof using RBC. intros i Hi. unfold pb. apply Z.mod_small. apply RBC. exact Hi. Qed.

Lemma PRE9_write : forall m (k : nat) a0 v',
  PRE9 m (Z.of_nat k) -> (1 <= k <= 15)%nat -> a0 = SP + 72 + 2 * Z.of_nat k ->
  v' mod 2 ^ 16 = gcode (pb BC) k mod 2 ^ 16 ->
  PRE9 (wbytes m (zw a0) (Z_to_le_bytes 2 v')) (Z.of_nat k + 1).
Proof using Hsp RBC.
  intros m k a0 v' Hnc Hk -> Ev. pose proof Hsp as Hsp'. unfold PRE9 in *.
  intros i Hi. destruct (Z.eq_dec i (Z.of_nat k)) as [->|Hne].
  - replace (Z_to_le_bytes 2 v') with (Z_to_le_bytes 2 (arr_get (NC BC) (Z.of_nat k))).
    { apply cell_write_same; cbn; lia. }
    apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16). rewrite Ev.
    rewrite (proj2 (NC_spec BC RBC) k) by lia.
    rewrite (gcode_ext (pb BC) (arr_get BC)) by (intros; apply pb_blc; lia).
    rewrite wrap16_mod. apply Z.mod_mod. lia.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). apply Hnc. lia.
Qed.

Lemma pro_blk : forall regs m1 m FC,
  CI m1 m (WI FC) -> LOC2 m1 -> arr_len FC = tsize t -> GCR regs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x804)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x918)) : word) m' s6u_rom)
    /\ HREGS R 0 /\ GI9 m1 m' FC (NC BC)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb HS8 Hmc Hsp LDL RBC RDL.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_10 ()) [] "#?VAp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005BS1Dp,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf2f1g006US1Ep,2dsp,1tf0p,2DLp,2HPg0084S1F!t~$p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O9g008RS1G!t9%2spp,1t!sD$f3O5g009gS1Hg00:AS1Ig00:_S1JQ1If2O2g00<7S1Kp,1tO1O3g00=PS1L!ss0f6O4f3Q!uOD6f5Q!uJ/4!uJ,Q!uELf4!t7E7f6!t705!t7Wg00>dS1Mg00??S1Ng00@FS1O!sh$!yL/1!ya71!s/11!ys+PO1S1QO1S1RO1S1SO1!s$'S1TO1S1U!s8,!s<%V!t@71Q!sO5W!ti:1Q1T!sR1O1S1X!vc<f7!v\06!v\V;Q!vW$AXS1Yf7O1!s5%C7S1Zg00DD!yV+O2S1[f8f7!yr$EWS1\f7g00FaS1]Q1]!sK$!uN-SO1S1^!u8%_O2S1`!sC$!}U$aO2S1b!u{7!~'$c!ut/dO3O!{F%G>S1eQ1>!s%$eQ!}h$!t}%GXS1fQ1Og00HaS1gp,2fxf<g00IhS1hQ1<!t:11!w7-1!wF1!x}+4O1S1iO1S1jO1S1k!t^'l!wg3!s=%mg00JKS1nO3S1of:g00JgS1pO5Q!t^'1Q!tY3!tV2!s%%!t/:qQ!t&%rf0Q1pO5S1sO3!uu%L8S1tf1g00M_S1uO2S1v!s@%N=S1wf;f0f9g00ObS1x!xv$O1O4Q16Q15O1S1yQ1Hg00PoS1zg00QOS1{f0g00R\S1|!wB$T2S1}O3S1~Q1H!#6Q$TRS20f3f1O2S21Q20f>f1O2O3!#6P$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2f0Q1NQ1OQ1VQ1WQ!{X?9!{X08!{XZQ1Yf:!{S$Q1ZQ1[f;f:O3Q1\f:Q1bQ!z3'!sP&;!sP/<f;!sP%;!sP,Q!zV7Q!zQ$!xl+@Q1of>!x%$Q!x%&Q!wm$Q1wf?f0f=Q!wc0yQ!w2'Q!v|%B!v|/!vw/!vq'!vl/Yf=!u'/?f>!u'%>!u'/!sD'@f?!sD%?!sD'!uGGDQ1ofB!uG:Cf0fA!uGBF!uGO!tw$BfA!tw%B!tw'g00UY!yD03mem!#9a3dsp,2ra!#<D-HH!#<I$DfCf1f@O@Q!#<h7CO5!|Y%W3S22!#<<0DO4!sB%XGS23Q1OfDg00YOS24Q1`Q1aO2S25g00YlS26Q!s%7g00ZKS27!~B$28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>Q1]Q1]g00ZjS2?!#3N&!#:M$2@!t>&A!{o'O2S2BQ24p,1S!#6i32!#3}04O1S2CO1S2D!st%E!#4,/2S2FO2S2GO5Q!u_&Q!uZ&F!#7Z$2HO2S2IQ2>!|u%5!{{IIQ1ofG!yZ:Hf0fF!yZBK!yZN!x,3F!x,$!uG&G!uG-!wH$JO2S2KQ2>!va&g00[GS2L!#B?%2S2M!y1$!sf6!v~2!wg&NO1S2O!vp,P!vK$1S!sl>jO1S2QO1S2RO2S2S!t\,!#:n9!s%$2DO1S2TO1S2U!tI%V!x:1W!tA;!z4$XO2S2YQ2>g00\XS2Z!uh&!uc@PO1S2[O1S2\O1S2]O2S2^Q2>Q1u!yJ+!s\1!sO%_!t`%`!sQ$]Q!zo+g00^7S2a!w4,bO2S2cO5!xM%!#4m$!s~%HQ25!v8$!z],HQ!zJUMQ1ofK!zJ:Lf0fJ!zJBO!zJK!sH%f0!t{&IQ!y~&!yg0JQ!y88JQ!xu&W!s<2Y!s<$!ws6JQ!wP4JQ!w8%!vn9K!tH9K!tH8K!tH>K!tH5K!tH4!sU,L!x65L!x6VQQ1ofO!x6:Pf0fN!x6BS!x6ZM!vV9N!vV8N!vV>N!vV5N!vV>O!t/8O!t/>O!t/5O!t/2!sS,P!w]5P!w]VUQ1ofS!w]:Tf0fR!w]BW!w]ZQ!v=8R!v=>R!v=5R!v=<S!so>S!so5S!so0!sQ,T!w+5T!w+VYQ1ofW!w+:Xf0fV!w+B[!w+ZU!u}>V!u}5V!u}:W!sQ5W!sQ-!sO,X!vN5X!vNV]Q1of[!vN:\f0fZ!vNB_!vNZY!u_5Z!u_8[!u_5[!u_4!sS'\!sS5\!sS0!v2GaQ1of_!v2:`f0f^!v2Bc!#BsN!ts$^!u-5_!u-2M!#P1K`!#P1/_!#P1]`!#MZ-af`!#KC$`!#P10!voEeQ1ofc!vo:df0fb!voBg!voL^!vDLb!vD0a!vD^c!vD/dfc!vD%c!#SO5d!sP/efd!sP%d!#SOPiQ1ofg!vl:hf0ff!vlBk!#SOPf!u'/hfg!u'%g!#SO6ifh!sD%h!#SONmQ1ofk!uG:lf0fj!uGBo!#SOSkfj!tw%k!tw'p,3HLbg00_O!yJ%!yC/!#M?$1Mg00`WS2dQ1up,1SO2S2eQ2d!#I&+a3S2fO2S2gQ2?Q2@!yb$!#Pt&!#Lp$hO1S2iO1S2jO1S2kO2S2lO2O2S2m!t4%Q!t/$g00bAS2np,1pO1O2!t6%Q!s7'!tg&2S2oQ!sf'p!tq%cTS2q!sU$gQ!sf2o!u,%O2S2r!sS&nS2sp,1F!#Mo&2RO2Q2H!wM%!sA11!#f\62UO1S2t!#N#$u!#M}+Q2@!sjA1Q!sU01FQ17O1S2vO3!sZ+!uc1!|Y$O2S2wO2S2xO2S2y!ywGrQ1ofp!yw:qf0fo!ywBt!#7wNmQ2y!un$pQ2x!tmGvQ1oft!tm:uf0fs!tmBx!tmO!td%MQ2rQ2w!tmGzQ1ofx!tm:yf0fw!tmB|!tmOrQ2wg00e=!#7lHy!#7l/x!#7lTS2zfFO<!{s%fHS2{!tG/fy!t>'Q2zO8!sL%gYS2|Q1O!sC%Q2z!#^E&hiS2}Q2z!#m\&jFS2~!sO'p!sO'Q1Z!uF-fy!vp&\!su'f!s7,!{g4!#hH$kUS30!w%$A!sl'0O1g00knS31Q1@O1S32O3O1S33Q!sQ'f{f1O1Q!s?%!wS%i231x!wX$!|i&!s$'!y7$!v$1z!v$+!w8/y!w8V34!vh$Q!vc%!s~$Q34!#\{%}Q34!#9g$!vY%z!tA$!sE'!vY1z!vH+z!vY3z!vY7Q!v+/|!v+4!v#5!|,Fp+01@Q1of}!|0:~f0f|!|0Ap+01!#iTN!w`2|!w`8{!#@`U!w]-}!#7T$!sw-|!xYW5!xE,5!xE/}!xE%5!xE7}!x4+}!xE3}!xEC!wU$!xHH!u_'~!u_4}!u_W6!u_,6!u_/~!u_%6!u_7~!uN+~!u_3~!u_GA!u_D!{#JDQ1o!zC$!{&9p+01Cf!ze$A!{0E!#o=N!wI$!s~$!wL3!x7$!{%V!wL'!sq2A!xBW7!x7-!v=$!x:%7!x:6!sE$!x+'!sR'!x@/!v}%!xCFD!xCF!uX7B!uXW8!uX2C!uX%8!uX:C!uD/C!uX6C!uXGE!uXB!zsJH!zs&F!zs=G!zs%E!zsEJ!zsO!wB4D!zgV!w?1F!#7f2!u-$!{f[!x#4F!wk/F!x#6F!x#GH!x#D!uH-G!uH7F!uHlG!u4/G!uH6G!uHGI!uH@!zGJL!zG&J!zG=K!zG%I!zGEN!zGO!w2'I!w27H!w2lJ!vv/J!w26J!w2GL!w2B!tG6K!t3/K!tG6K!tGGM!tG>!xQJP!xQ&N!xQ=O!xQ%M!xQER!#WUO!v12M!uu/N!v16N!v1GP!v1@!sq'O!t,6O!t,GQ!t,<!w6JT!w6&R!w6=S!w6%Q!w6EV!w6O!u[$Q!uo6R!uoGT!uo>!so'S!soGU!so:!v^JX!v^&V!v^=W!v^%U!v^EZ!v^TU!uYGX!uY:g00lP!#UTG!#5E/W!uf$!#5JRfcOG!#T[$mcS39!#6N%WQ2bQ2vQ28Q!$J0&g00nlS3:Q1I!t7$O2O7Q1MQ!sZ/4!s]$@O2S3;!se2Q!s`%,2DLO2S3<!sc5F!sX$:!u,$!$@c1!$CV'S3=!s,%>!sv+HPO2S3?!t[6!#Gx$!$Ab1!$/P'kO1S3@!st%AO1S3B!$/H,3C!v\'Q26Q27O1Q!tA-D!tA$D!tAE!#a_,2TO1S3EO1S3FO1S3GO1S3H!uL'IO2S3JQ2@Q28Q2J!t8+BCO2S3K!t8%23!uS@2Q3AO!$1]-3L!vm'3!#w5/!t{<!uy1MQ2:!yR$!sa5W!#qN$OL!s|G!s%%!#dO$!t-/N!sk%SL!#rP&!y[,MQ2HO2S3O!tQ%!#u;$!s$3!wC0X!zo5Q!zj+W!zj4XQ!z_6!zR3X!zR,3>Q!yy4XQ!y<:D!sO5!xI/!x<3XQ!wo?XQ!wO<X!wO=XQ!v}9XQ!vr?!#6ZI]!#6Z%[!#6Z<\!#6Z$Z!#6ZD_!#6ZM!vp+Z!x\?Y!x\4[!x\G[!x\A[!x\K[!x\A[!x\@[!x\=[!x\=[!x\:[!x\B!u+-\!vAG\!vAA\!vAK\!vAA\!vA@\!vA=\!vA=\!vA:\!vA>!{uJa!{u&_!{u=`!{u%^!{uEc!{uW^!x'G_!x'A_!x'K_!x'A_!x'@_!x'=_!x'=_!x':_!x'@!u&-`!urA`!urK`!urA`!ur@`!ur=`!ur=`!ur:`!ur<!zuJe!zu&c!zu=d!zu%b!zuEg!zuWb!w\Ac!w\Kc!w\Ac!w\@c!w\=c!w\=c!w\:c!w\>!u$-d!uQKd!uQAd!uQ@d!uQ=d!uQ=d!uQ:d!uQ:!z,Ji!z,&g!z,=h!z,%f!z,Ek!z,Wf!w;Kg!w;Ag!w;@g!w;=g!w;=g!w;:g!w;<!t~-h!t~Ah!t~@h!t~=h!t~=h!t~:h!t~8!y9Jm!y9&k!y9=l!y9%j!y9Eo!y9Wj!vhAk!vh@k!vh=k!vh=k!vh:k!vh:!sa-l!t]@l!t]=l!t]=l!t]:l!t]6!xEI21!xE&o!xE<20!xE%n!xED23!#gDN!u3'n!vG@o!vG=o!vG=o!vG:o!vG8!s_,20!t=<20!t=<20!t=920!t=4!w\J5!w\%23!w\=4!w\$22!w\E7!w\V22!v#=3!v#=3!v#:3!v#6!s]-4!sx=4!sx:4!sx2!vwJ9!vw&7!vw=8!vw%6!vwE;!vwW6!ub=7!ub:7!ub4!s[-8!s[:8!s[0!v=J=!v=&;!v==<!v=%:!v=E?!v=W:!uE:;!uE0g010D!#e[S2<!sp$!#e[Rp+01IOG!w<0<Q2MQ2>Q2b!ts/<!#^^&JO2S3PQ2>g011VS3QQ1Ip,1t!t~+i241tn0112400030!s#$S3R!xM4=!t78=Q!t+$Q3R!xILB!xI&@!xI=A!xI%?!xIED!xIW?!uA8@!uA-!vA$3QQ3Qg0136S3Sf0!$#p%d!wr$!#d}'R!#c2&S3TQ2af0!$H3$M!$Je&!s8$g014TS3UQ2vQ1K!sJ%O2!so-!%+Q32CO1S3V!t#%W!#dB-S3X!t/+!#E}&!sz'!s:$!s2$Q3>O!#>K-!$Ma$2MCO2S3Yg0151S3Z!s8$Q2Zf1!t`'I!sT+f0O2S3[Q3Zf0Q1Kf3!sI'!sF&!#kp,f1O3S3\O2Q3ZQ3\!uN1!s%8;!u@%]!#fk/!s9$^O1S3_O2O2S3`!xE%i251i!xJ$5!xm$IQ1J!#m;-a!tm'3!$W;Jp+02G!#~F&f4p+02!$&PV;!$}a-f5!}Z'2IO!tw1+02HO2Q1Kf6!tt%!%;4+f7p+02LO!%9zD!sN$p+02K!u/+8p+02J!u/V9!{\,LQ!$ys-Q2Lf9!xW$!|#-M!$eI'f:O1!s@/!$mD&!$vP-Q2af;!yB%O5!$Ay1p+02Op!$A|1f<!sq$!u=V8!$:v'2P!#mf$!sx&=!t7&!$'^U!$3{+f>!t#&!$3yU!#JI&2R!v4-?!}Y%!#_g%f?!#h\,2QO2O7!s],SQ24!s`-@!$U?&!se-@!#`L&!wT+T!s[/LfA!s[%HO2!#<l,!sS+U!sP-B!sP%!xs,a!s9%!sV/V!t'1C!sY%J!s^%3QQ1IfC!xV+!#9F2!{v'g015MS3bg016VS3cfDO2!sc&D!sc=3i263Csd!~a$6i274Cdyn!s4$7i283Cmc!s3$8i293CDL!s3$9i2:3CFC!s3$:i2;3HT!s@%;i2<3Ha!%8B$<i2=3Hs!sg%=i2>3C48!s3$>i2?3C32!s3$?i2@3C16!s3$@i2A3HC'!s3$Ai2B3HR!#9r$Bi2C3L!tC&Ci2D4HLO!s4%Di2E2HB!s2$Ei2F3L!tw&Fi2G3R!s3&Gi2H3H!uF&Hi2I3HttpB212If0Q3Sg017gS3d!#:&'3TQ2aQ3d!#9l2!s9$Q!#9h&!sG&O2Q!#937!sf'2d!s3'!#9513YQ!#8{+!ss,!#8|$!#8r+!t5-`!#=$,!#5c&3a!sJ+!#7POF!}H'Q3dp+02E!#7QbQ3d!#7R'H!#7R4GO2S3e!tz/L!sa0+02K!#7WIKp+02J!u62I!#7X`K!#7X2!w=&S3f!}g/L!#7\'!sF%!#7w0!#7]6!sn+g!#7a9N!#7a2!uG&M!#7b`O!#7b-!sy&N!#7ca!sm&O!#7d`QQ3g!#6p'!|#&!#7X&PO2S3h!#7[-RQ24!sW$!#7N-!s\&!#7O/S!sO$f!#7B;T!sC$>Q3g!#7X2!s?$!#6s%1VO5g019GS3i!z~$V!#Fl%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!#4K$!#4I$9aS3j!#4I2j!#4I4j!#4I/j!#4I@j!#4I-j!#4IBj!#4I;j!#4IEj!#4I]jp!#4Ihj!#4I5!#4<%j!#4<4!tD$!#4<Z!sc$!#4<t!w0$S3k!#4<:j!#4<I!sn&l!#4<L!uG$!#4<pjp!#4<gjp!#4<gl!#3^,!{r$!#4/5l!#4/2j!#4/9k!#4/>kQ2>Q3l!#4/4k!#4/+WO5Q!#4&%W!#4&~!#4&F;AS3m!#4&2m!#4&4m!#4&/m!#4&@m!#4&-m!#4&Bm!#4&;m!#4&Em!#4&]mp!#4&hm!#4&<m!#4&4!tD$!#4&Z!sc$!#4&t!w0$S3n!#4&:m!#4&I!sn&o!#4&L!uG$!#4&pmp!#4&gmp!#4&go!#3Y,m!#4&9o!#4&2m!#4&9n!#4&>nQ2>Q3o!#4&4n!#4&+X!#4&+X!#4&~!#4&@!#Qb%103010101p,3Hmcp,3RDLp,3LDLp+0!u8%?p+02>p+02=p!#g$%1hp+0!$O0$WftfpflfWfSf6f2f1OCi2J2t0!t6$J!}B'bQ3cp,1tO2S3pQ3RO3g01<aS3q!sE$RQ1I!vR,C!#cW$f0O5i2K1z!u/$Kf1Q3pf0O6!sO,B!#d$&pO5g01=?Q3c!sj'g01>PS3rp+0!~[$tO6Q!#g=-CQ3p!#h,$?g!tk-s!#mh1C!x-$p!$H?%t!sX%A0!sX-u!sX;JO2S3vQ2:g01B9S3wp!%C?2!sU/1FQ1!#>w%xQ2:!%Cn-!t%5]O2S3y!t%%C]S3z!sR'!#84-!s]+D!ua%Q!uS4DQ!uH$Q!u:4DQ!u/$Q!u&:DQ!tr=DQ!tg$Q!tb3!#k'II!#k'%G!#k'<H!#k'$F!#k'DK!#k'VF!vL;G!vL;G!vLAG!vL>G!vL<!sg-H!tG;H!tGAH!tG>H!tG8!wkJM!wk&K!wk=L!wk%J!wkEO!wkWJ!v1;K!v1AK!v1>K!v1:!se-L!t+AL!t+>L!t+6!w5JQ!w5&O!w5=P!w5%N!w5ES!w5WN!unAO!un>O!un8!sc-P!sc>P!sc4!vQJU!vQ&S!vQ=T!vQ%R!vQEW!vQWR!uM>S!uM4p,3Hsp!v6$dQ1dp,!%~O$3{Q2!s3%Q2lO2S3|O2S3}p,3HS8!#hi'EAS3!%+O%HO2S40Q1u!%EG$tt!sy&3TQ!%fj,4!#K5&24!s=+!#J{'!sL'!#J|:!sF'!#J}$!sc'>O2S42O2S43O2S44O2g01E!t&'!#>D%~!t<,2vO2S45!tx$g01G;!sP'!t<+!#yN$7O1S46O1S4!s0$8!vn,2S49!u:$!s7&Q1FQ3=O1S4:O2S4;!tP$HW!tP0!t~+24!uf$@!su-!uY'O2!t`$J3!t`,!vb&XQ!%n\+!tH$L!tH,!#xq'!%lz,!v,$<!us-!sV'!wm%=!us$S4>!w'%4<Q4>!{EJ`!{E&^!{E=_!{E%]!{EEb!{EN!ts$g01KO!v<31VQ3p!v6%3pQ1X!ut%?!ut,!#A{%!uk&@!uk&?Q4@!ukJ!$NP%2!$NP<2!$NP$2!$NPD2!$NPN!ts$g01Li!zc1uQ3s!#~z%s!%NM%2XO2S4AO2!z<$NCS4B!#Ej+e!#M<$!%LS33FO1S4CO1S4!%xl$4E!s,%FQ!#F>$np+01Dg01OYS4G!t6$kO2S4HQ3ZQ1u!$mi$4I!tc&2k!tc%1uQ2lO2!uY+000S4J!sK'!sY$Kg01PAS4Lg01P]S4M!t&%f1O3pB0000i2L2Ha!v&$LS4NQ4KQ4L!si'!t'/!sF$Og01QAS4P!#4;,QQ!%Qy$1u!s7&R!s4&40!tj3SQ1ni2M6__sat9pB212Mi2N7!s6$1!#Jp$Ni2O!s7&1!s7$OS4TQ4Lp-0!#5c$R2S4Ug01RRS4VO1g01S>S4WQ!s3'^S4XQ1If1O2S4Yg01T<S4ZQ1I!sE$TZS4[g01U>S4\!s;'UiS4]g01VHS4^Q4^g01VhS4_g01WHS4`Q!sQ&Q4]Q!sG$Q!sB%lS4a!sB:XPS4b!u#%Y;S4cQ1IQ1uO2S4dg01Y^S4eg01ZES4f!sA$3O2S4gO4g01ZhS4hO7S4ig01[HS4j!t27f3O6S4kO7S4lQ31Q4^O1Q4iO8g01[l!sX,_O2S4mg01\NS4nf0f2Q3iQ1zg01]@S4oO2S4p!|K$!s9$`f0f2O2Q4oO3dg01^L!u0%f1O3S4qO4S4ri2P4__ff!we$Pi2Q8__varmap!s8$Qi2R5__wi!#xn$Ri2S4__x1!y{$Si2T4__p!s4%TS4s!xG%Q1MQ3[!w{%t!yW%!s3%u!z@-S!s+$TS4vf0Q!%Y+'Q4FO2S4w!#<0$4xp,1Sp+01gO3i2U7__arith!tZ$Ui2V;liafast_de!t~%VQ!yw-Q4U!y`$Q!yh&Q4YQ!yT&Q4[!wO7Q!y69Q4kQ!y49Q!y/'^kS4y!tB$gQ!y8%4FO2O3S4zQ!y5$_NS4{!s>$!sD$!~1%|Q10Q2jO!wW$}O4Q!yC%~O7S50!xx,!tI>Q!t-$Q!t%&|Q1<O3S51!sq&O8Q4mQ4r!xL%!x@%!x7%!x/%!x#%!w|+f1!wP%f0!wN%52!%\<&53!s@&1!s@&4Q2A!#3X/!x>&f0Q!#69$!w|&!wq%!wb%O:Q1MQ!%\|$4wg01`1S55Q3c!#=:$qQ2dg01a<S56!s;$p,1S!#:C$4F!}#%57O2!sQ'!si%bGS58!si0Q24Q!s9&!#7e%2_O1O1S59O2S5:!s|&!sq%O2Q!#8C-f!%a7$!#7p%op+01j!yhz!xB@!#3i$dO2S5;!xM$g!y2'5<Q4kO7S5=!y5Jd!z=%cUS5>Q1IQ!s+%!zd+1_O2S5?O3S5@!s9'a!zw$5A!y[Y!~O$df0O2S5B!~V$5C!#9<%1]Q1]f1!tC&D!&6b$5E!y^:3|!&3d%3HspO3S5F!yc/!~G~!~G=!vV$eQ!}a,5GO7S5H!wRJy!wG$AQ5;O3S5IQ4eQ!}a`f0!#5~$5JO2S5K!{c'E!yQ&L!}Z=3{!vz2M!}_;24!%j3%2S5NQ!}e2Q!}`&Q1b!#K&%d!}_&O!}_-5NQ!}Z35:!sY%!sN%!#E5$!#C{%0p+02iQ1hQ15Q2]!&Hw$5PO2g01d8S5QQ3JO1S5R!#E$%!s\61FQ3VO1S5S!sd&TO2Q5QQ2bO1S5UO3!t:9@!sT&V!sT%1`O1S5WO!%:GK2l!#Fs%j!#Fs<kf!tB'!#FsBn!#FsJ!#Gk%!uH-kQ5PO2Q!vA7lQ!v'%!u{3lQ!um%W!%qz'!sC-m!s[:m!s[,!v@I30!v@&n!v@=o!v@%m!v@D32!#J5M!u,/o!uE930!uE,p,3Hcfg01eB!#s|$!&G/&!%:j1!#UE$1d!$k<%}!|F$!%nm$!&Ts'!|I$XQ1dO3S5Y!u_$\!sw%Q!s=+Z!}#-gQ5X!|\$!}Y&!%qZ%5[!sG'o!sG0!t`+!sL%\O2S5]O2S5^O2S5_!w_J!$_%%3!$_%<3!$_%$3!$_%D3!$_%N3}Q5_Q1MQ5YQ5^!t|J!$]-%3!$]-<3!$]-$3!$]-D3!$]-N!ts&MQ5ZQ5]!t|J!$[m%3!$[m<3!$[m$3!$[mD3!$[mN!ts&MQ5[Q5\!t|JA!t|&?!t|=@!t|%>!t|EC!t|O[Q5\g01fZS5`g01g;S5ag01hIS5b!#C#$3@g01iUS5cp+03Bg01j_!#HN$k<S5d!$[}$SQ!s0$Q2b!s/&1`!s8'!#\l&!s>&u!s/%!$&;$!s:1!s/@!#}^%!&Kh246O1S5e!$U{%5fO2S5gO2S5h!szE2cQ4UQ1IO1O3!s$?S5ig01k\S5jO3S5kg01liS5lp!$`B$3?!#|p+!#|c+O6g01n=S5mO4S5nO3S5og01oGS5pg020US5q!&SW7!s%X>O1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;Q3IQ28g021cS6<Q2:g0231S6=Q1uO1O2S6>O4S6?Q5dQ5aQ5pQ6;!x4'1Q!%E\'6@Q28Q!sg$Q6=!#bM'1S6AO2S6BO4S6C!sj7!sm%GO1S6D!sr'E!sr02@!tV%FO4S6G!tV9!sb,H!tV4!&Rc'6I!so%JO4S6K!so34EO1S6L!tI1v!sX%MO4S6N!tI94!tI+O!tI4!wG$P!sj%QO4S6R!uy<4CO1S6!&lV%S6T!sr4PO1S6U!sr%VO4S6W!v%:!sj+X!sj32NO1S6Y!sj%ZO4S6[!sj%g024?g025MS6\Q!y'%!sw+!s%+3!v@$]O1S6^O1S6_!t7'`O3S6aQ6\Q!{~+!yt%bO1S6cO1S6dQ2H!sy$!s`$eO3S6fO2S6g!v/:!s%$!t:%hO1S6i!t:'j!wg1H!uC%kO4S6l!v/:!sb+m!v/34!{~$n!sj%oO4S6p!wg<!tV%q!sr'r!wg4iO1S6s!sr%tO4S6u!t^:!sj+v!wg4!xs$w!sj%xO4S6y!v><!wJ%z!sr'{!sr4[O1S6|!sr%}O4S6~!t^:!sj'70!uJ4QO1S71!sj$72O4S73!t^9!xz+74!tV4OO1S75!sj%6O4S77!sj-!y-$2>Q!#6O-!yH$78O1S79O1S7:O1S7;O4S7<!zm+6YS7=Q1}g027gQ7;Q!#4_&4S7>!t-1]Q2>!sE/!#4y&!sf'8Y!sD'!sL/@Q4UQ5aO1O3S7AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7NO3S7OO3S7PO3S7QO3S7RO3S7Sg029KS7Tp+03@Q3JQ2Jp,2BCQ1uQ3Jp!%qY$nQ4L!#Tc2g02:nS7!#;K$!#Tm+!#Y5VdQ4eQ4d!#TS&7V!sVCg02;LS7W!#`'&JO2S7X!#TH&7!#TH:Q!#mr'1uO2S7Y!#l8&!sf$ZO2S7[f!#j%$Ui2W7!#c4%!s7$WS7\p,3R!v8%7\O2!#Wx$Q!#WuA!#V_D!#Zz'3IO2O3S7]g02<3S7^!sG&!s7%ZS7_!sU$|Q4dO3O3!ue&!#W,@Q1IQ1H!vC$4f0!t1$S7`Q24Q7`!#wL%1uO2!#C{%12Sf0p,1SO1!#V^2eQ4W!&3c$7aQ7aQ1!#Q%$?Q7aO1S7bg02==S7!#`$%3AQ5RQ28O4g02>CS7dQ7af0O2S7e!#O+%Ig02>eS7ff0O1Q!#AH+@!#AH6Q2:Q1uO8O3O2i2X2bs!uU$XO2eQ1eQ!ta/7bQ!tT/QQ24g02?bS7gQ!#E^$CQ5k!t?CO6Q5mO4S7hQ6;O2S7i!we%1!uK$Q!u<,Q!u7&7gQ7hQ6>O2O3!#GM%!tl$!#G1+Q5nQ6?O4eQ5`!~}$oQ6CQ7RQ!}37!#~P%!#k+%6@O2S7j!}D>Q!}?n!#b4$!#}G&S7k!z$+!sc?7kQ7WQ!}<Q!t2,l!}A$!ul'JO2O2!}@'!}5'm!}5'!sL&7m!}:v6@O2O3Q!}2-Q!},+7kO3S7n!}0Y6@O2!},1!us,o!}5G!{J@7j!zX=!|iG!tZ&8!zz1!|hEQ7i!vQ%!{~CB!{~BC!{~1GQ7Q!{~72@!{y+EO2S7p!{y~!{y/|!{iH4|!{iN4KQ3Z!uG$!{T8q!{T&2@Q7q!{OwE!{O=4|O3S7r!{OZE!{O22@O2S7s!{Jep!{J`2@!{EZE!{EFF!{EBG!{E1KQ7P!{E76I!{E+HO2S7t!#8@~!#8@26IO2S7u!#8;Hu!#8;S6I!$/`$6I!{X:v!{X&6IQ7v!{XwH!#8%=uO3S7w!{XZH!{X2!vh%x!{Xet!{X`6I!{XZH!{XFJ!{XBK!{X1NQ7O!#7w7v!{X+LO2S7y!{X~!{X42vO2S7z!{XIz!{XT!t,%{Q3Z!u]$!{[8|!#85&vQ7|!{[wL!{[>zO3S7}!{[ZL!#852!ud$~!{[ey!#85`v!{[ZL!{[FM!{[BN!{[1RQ7N!#857P!{[+OO2S80!#85~!#853PO2S81!{[H81!#85TP!#85%P!{X982!#85&PQ82!{XwO!{X=81O3S8!#SBY6O!#852!vh$4!{Xd80!#85`P!{XZO!{XFQ!{XBR!{X1WQ7M!{X8!%=p'6TO2S85!{X~!{X5UO2S86!{XI6!{XUU!{X&U!{X:7!{X'UQ87!{XwT!{X>6O3S88!{XZT!{X3!vh$9!{Xe5!{XaU!{XZT!{XFV!{XBW!{X1[Q7L!{X8Y!{X+XO2S8:!{X~!{X5YO2S8;!{XI;!{XUY!{X&Y!{X:<!{X'YQ8<!{XwX!{X>;O3S8=!{XZX!{X3!vh$>!{Xe:!{XaY!{XZX!{XFZ!{XB[!{X1gQ7K!x@,!xC5g02@lS8?!sA$X!'k$%S8@f!{N+O4S8A!xg,!$C87g02AJS8B!{oVzQ4e!$Fv&!$TP$!'U?%2S8CQ5;!y1-!|#@C!$HY/O7S8D!$D#'!tgX!{'2`O2O3S8E!t5$!sB$!u'%8CQ5?O3S8F!#Kn&HO2S8G!u-J!sq%!sc+6eO2S8HO3Q4eQ7]!uD+!$EWBi2Y4__x!y,%Y!xY&!$CT%2!$IN%dO2O2Q2df1f0O!xT$!sI'24f1!uX$S8JQ24Q1]f2!$I~$8K!uF$O!'-R&8K!tq$!sX%3IO2S8L!$38$!$FF1Yf0!$;h'f3!$Py0!$F;+7g!zr$;O2S8M!tP$!s<-dO2S8N!tN2N!tN'Q8M!#lS$2!{k6g!{k1lQ7J!#R-7H!#8E'jO2S8O!#8E~!#8E+8G!{9IG!#c#NRQ3Z!uG$!#827P!#Qp&HQ8P!#82vj!#82=GO3S8Q!#82Yj!#Qp2!|m$R!#82dO!#Qp`H!#82Yj!#82Ek!#82Al!{E1pQ7I!#@d7n!{E+mO2S8S!#@d~!#@d3nO2S8T!{PIT!#@dTn!#@d%n!{X:U!#@d&nQ8U!{Xwm!{X>TO3S8V!{XZm!#@d2!vh$W!{XeS!#@d`n!{XZm!{XFo!{XBp!{X1uQ7H!{X8s!{X+rO2S8X!{X~!{X5sO2S8Y!{XIY!{XU!$ux%6s!{X:Z!{X'sQ8Z!{Xwr!{X>YO3S8[!{XZr!{X3!vh$\!{XeX!{Xas!{XZr!{XFt!{XBu!{X1yQ7G!{X8w!{X+vO2S8]!{X~!{X5wO2S8^!{XI^!{XUw!{X&w!{X:_!{X'wQ8_!{Xwv!{X>^O3S8`!{XZv!{X3!vh$a!{Xe]!{Xaw!{XZv!{XFx!{XBy!{X1~Q7F!{X8|!{X+{O2S8b!{X~!{X5|O2S8c!{XIc!{XU|!{X&|!{X:d!{X'|Q8d!{Xw{!{X>cO3S8e!{XZ{!{X3!vh$f!{Xeb!{Xa|!{XZ{!{XF}!{XB~!{X073Q7E!{X77!$>Y'70O2S8g!{X~!{X471O2S8h!{XIh!{XT71!{X%7!$>G98i!{X&71Q8i!{Xv70!{X>hO3S8j!{XY70!{X2!vh%k!{Xeg!{X`7!$>8Y!vG$!{XB72!{XA73!{X17Q7D!{X85!{X+4O2S8l!{X~!{X55O2S8m!{XIm!{XU5!{X&5!{X:n!{X'5Q8n!{Xw4!{X>mO3S8o!{XZ4!{X3!vh$p!{Xel!{Xa5!{XZ4!{XF6!{XB7!{X1<Q7Cg02AnS8q!sN+!'xM+!%pL'PQ3q!$od'!w,'!s4$f0O3!t<$K!y0fg!xu$g!x\Qf0!tR%!x@'2MC!xA1Q3~!%u&%?Q2@!x{$Hg02C>S8r!$nA$8s!#hP$tO2g02C^S8!&J:$Q8t!uL%!%/r&!s%'5dQ4Vg02DAS8vg02DmS8w!$VV$EVS8x!s1%F?!s-&`S8yQ17!#m]$zg02G>S8{!zh$;!{d$!sc$Q!s9&:O2S8|!s:19O2S8}Q!t3'GgS8~!s1%HPS9!tk$2HO2S91!sX'!&ko$O2S9!t/$~Q1IQ!sD,7O2S9!$s+$94!$s5$g02I9S95O2!x/'O3!x1+!#qI$!s+&@f4!#qT%4O2S96O4f!sH'!s=%3O2S97f4!#qk+O4S98!#qmA!y3B!#qE$!t@$9!#35,!$JW'!sF%PO2S9:O3Q7k!#3='S9;!%64+!%<%r3TO2S9<Q4e!tQ'!vz$=!{'+!t$W!uQ$9=!uT&7zQ99O3S9>!#q@$!tG&XO2S9?!t6+!%Ie86O6S9@O7O7S9A!u|[i!}nEWQ9:!w5+BO7!t9,!sz_!%:Q+7O8O8!%:WGYi2Z4__x!#4E$Zi2[4__x4!s4$[!s+$T!~,3!#3N$2Q!%[D&f3!%[=0S9C!#;x%3Tf!%fz&dQ24f2!sW$v!{X%D!%^Y%f5O2O2S9E!#<U'f!s6$FQ3Zf!sD$S9G!%_$+u!t=$3Zf3Q2A!#tm/!s+/!#ty'!s+$Z!s+$[!s+$Tf0Q43!%^-,!%]c'!%_;%!#7O$Xf[!%wt$O8!#;7/3O6O8!#9zG!#Je$dO2S9H!#u_$1Q2>!#:,>;!#:,A<!#:,0>Q7B!#9=%4sQ4vf0!&,f,!uB%O2!#:8%!u@$!#wo/S9IQ2d!#wV&!$}['9J!s9&!t\$!tR5>!tR1?Q7AQ!#;T-!+8<%Q1up+02V!#;P$!s7$!#?U&1u!#;L,!#DDI!#D,A7^!$nS+!#CK<!tL&Q1uO3!#C>0Q3~Q1uQ8tO2Q8u!s1%!#F/`!$p$D!}g2!#ER>!$oe+AO2S9K!#EM2!zSM9HQ2]!zHE!x}+!zM@!$j@0!$u^+!&&w&uO2!t'&9JQ9JO3!sh4@O4eg02Ie!sj%O2O6!s$Ig02JFS9L!st/!$wR$6?Q7SO3O4S9MeQ9Mg02KS!t,$!tI'AQ7hO!$z<&7@!s/'!$x;'!$xc&!$y:&Q!$y}'!$zr'!${g'!$|d'!$}Y'!$~V'!%#K'!%$H'!%%z&Q!%&o'!%'l'!%+a'!%,D'!%->'!%/3'6?!w#'!%43<!s$1S9Nf0O4Q!vF+AQ7hQ9NO4S9OeQ9Og02LgS9P!wm$!%BK&DQ5PO2S9Q!%E}63DQ5TO2S9RQ5UO3S9S!sG6VO2S9TQ5WO3S9UQ4LO2S9VO2fHQ9PQ9SQ9VfD!s1$UQ4LfCQ1nO4O!'~z&!sr$9QQ5QQ!$rg'D!$rg0Ap!$rg=9Wg02MBS9XQ6;Q6=Q3!%1D$9YO2!&9|$!t3+R!t3&9WQ5qQ6bO1S9Z!sL4T!sL,6d!sD&4L!$-<$S9[eQ9[eg02NPQ9W!t{&dg02O^S9\!#EL$P>S9]O2S9^g02QLS9_!{|$]Q2]Q9YO4Q5dQ9^Q!s=+5SQ9Z!s=52@Q6dO4Q4UQ9^!xu'S9`O3S9aeQ9aQ9PQ1MQ2eQ3Zp,1!+d>:!s%~!s%B3^!%++$!s${S9!x2$cO2S9d!%ME%!$[''bO2S9eQ3ZQ2bQ!sJ%fO2S9g!sM01`O2S9hQ3ZQ1`!sM&iO2S9j!st1!%v?+9k!sz$!%v?,!uf&1Q11Q5eO1S9!+uD%S9mO1S9nO2S9oO2S9p!s{&!#81'!sd%9m!sT%qO2S9rO2S9s!sO&!&Dc,!sD%tO2S9u!sj$[!ss33_O2S9vO2S9wQ1MQ!s+/!u@+5hO2S9xQ3ZQ5h!tN'b!tN%yO2S9zO2S9{!t&3!sB%|O2S9}!s|$!s+-!vD,!v]$~!v>$c!sY%:0O2S:1!~t%:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2Q9PQ2eQ9d!#A>1!%hn'2E!$9u1!#QW-!#T$>!#Ii8!%fzKgQ!%-r'!yY$:!#K@&!%\<O53Q3Zf1!si$!%fP@!u^3O4Q9PQ9gQ:>!s/$eQ9f!ur+!s%%Q!#TN0Q8v!#SK&!#S@%Q92Q93O3S:@O3Q!#RI0S:A!#RL797f2!$Dk,:B!$Dz/:C!#R3C!#OfU!#P]$8C!#OBA5O6O7S:D!#R;v!%g3$!#Q}+9@O7S:E!#PP]!u:97O6S:FO7S:G!%h4M!#a{+8CO3S:H!zJ+!#P3J!#P'$!zZ%i2\4__p!#DF$\i2]4__p!#IF$]!ys6!#Op'1O2f!~H$!%hZ,3!#Oe$S:JQ1MQ9Ff!~U$K!#3D&4f3f!~v$L!#OMMT!s+$\!s+$]!~j$Q3|Q44!%Z2%!#OL'1Sf^f`!|J%9S:M!#3,7!uG7!|?5!#\m'!#[~$!#\O$vO2Q8}O3Q:@O3!|O6N!|O2!|:$!|T&6!#[T1:O!|GZ9@!#YI]8CQ!#Y;&!#Y0,!suV7k!sj$9!sj':FO7O7O7S:P!|1[!|-98O6!#32A=!{v$!%m=&O7S:Q!tQq9O6Q4~O7S:R!}YI:HQ7WQ!#8o,!}KV!#ZH&!}I$!}A%i2^4__p!#Zh$^!{1<1Mf!+<:$!$Op%!#Z5'!}['!#Zv$!}`'O2O2S:SQ1Mf7Q2df3!%y~&:TQ1Mf9!#[/'4FO!%zB':UQ3ZQ:L!#:f0!#ZMI!~+/!s+$^f0Q2eQ3{Q42Q4!#Z_+!~>?;S:V!#;e5jQ:=!s/$hQ9i!#>Yb!%xFNQ5@!#>NW!%wV&5D!#>O6Q!%w/o!%v;J5@!z~2!uGOKQ3ZQ5D!#@p9Q!%uT1!w|%pQ:<!s/$kQ9o!u[b!#i@\48O2Q!$\e-Q4k!#fG-i!%}4U48f0O2f1O2Q!&0a6f0Q4;!#K/'f\!#FYo!v$;!%|fH!v1%:O2!#]g+!#GOTn!se,!%|bX!tO$2!#GZ%n!#GZ949!va<!yw&sQ:;Q9PQ7YQ9rg02QlQ1IQ2dg02RZ!s1+SOO3Q1uO4S:WQ3ig02T4g02TZO2S:X!sq&uQ::Q9PQ3YQ9tQ9I!#??-Q!#?9>x!s+$zQ8|!#uG+}!#u<08O2Q!#t=&Q!#t89!#sMD!#rLD!#op[:FQ!#oC0!xxLq!xx-!#;Uc!w359CQ9E!#:b$9G!#md&9q!#:;Zf0Q3Y!#mkF[f^!#kQ%9!z557[Q:9!z5&7ZQ:WQ!y\+wQ:8!zO'v!s@'S:Y!sC'7Q!s2,6!s2'{Q:5!s/$xQ9z!#8Z~!#8Z,!#:{%!&4>,51!%Md$:Z!#E'%!&4<'5fO2O3S:[O3S:\!#94Y!#ZR%!%rV&5D!s}$S:]O2S:^!#9JE!#>4~!#>4,:\!{D-yO2S:_!#>?Y3ZQ:^!sj$!#>?C!yT&}Q:4!yT'|!yT,`!sC'3Q!s2,2!s2&:1Q4L!s;$~Q:0!#L}A!#L9,!#KoD!#IiD!#H`D!#H%J!zM/:ZQ:HO3S:a!#H7q!s+$!#H/<:SQ:TQ:U!zi0:LO2S:b!#G4fQ!#FX0!#[';!#ZO,!#Y}D!#XtD!#X'D!#WIJ:aQ7WQ!{v-!#W;V!wW0!us6IQ:JQ:K!|L$b!|L1!w@C!w:0Q:!#Eh2!#nz&!s$;!#d>-g02U@S:c!#o<%E!#o<0B!#o<>:dQ6:O2S:e!$?$$:eQ9cO2!#iZ1:cQ:dQ6bO2S:f!sO&f!sO>cO2S:g!sO&g!sO=78O2S:h!sO&h!#C1$!sO89O2S:i!sO&i!#=`$!sO8!uC$j!sO&j!sO=26Q7:O1S:kO2S:l!sW&l!$Av%!sW9:kO1S:mO2S:!$mA%:nQ!'Zu$!sW:mO1S:oO2S:p!sW&p!sWAoO1S:qO2S:r!sW&r!sWAqO1S:sO2S:t!sW&t!zF$!sW<sO1S:uO2S:v!sW&v!sWAuO1S:wO2S:x!sW&x!sWAwO1S:yO2S:z!sW&z!sWAyO1S:{O2S:!$WR%:|!sW'!#ug&!s$;S:}eQ:}eg02VJQ:dQ5dQ9\g02WYS:~Q1IO2S;0Q9_Q!s4$Q6:Q9cO4S;1Q5dQ!s@0b!s@&2!s@4c!s@&3!s@378Q9nO4S;4!s@49Q9qO4S;5!s@4:!s@&6!s@3:kQ2JO4S;7!s@4mQ3_O4S;8!s@4o!s@&9!s@4q!s@&:!s@4sQ9yO4S;;!s@4u!s@&<!s@4w!s@&=!s@4y!s@&>!s@4{!s@&?Q4UQ;0O1S;@O!$#A@;AO2S;BeQ;BQ9PQ1!'f8+!#5$,D!$Hd87f0O8S;C!yZ%;C!|G&S;DpB!+XL$M!swQ!$B\$!s|%E!s|&E!s|+F!s|%S;G!t#T8!sz%H!sz&H!'<p%S;I!sz'J!szT9!sz%K!sz&KQ1FQ3]O1S;!|Q$S;M!t&'N!t&T:!t&%O!t&&O!uz+P!sz'Q!szT;!sz%R!sz&R!#6x%!sw'S!swT<!sw%T!sw&T!ts+U!sz'V!#xl$;WO2S;XO2S;YO2S;ZO2S;[O2!$&3$X8S;\!t5$f0O2Q;DepB0123Q9PQ;GQ;[Q1IQ;\!tR$!sH%F!sH/JQ;Z!so%YV!tq$!sJ%I!sJ/NQ;Y!sJ%Zc!u8$!sJ%M!sJ/QQ;X!t8+BC!sH%P!sH/SQ;W!sl%\Ap!'=O$!v==f0O8!sb-V!$OK%;\g02]!'4\$1!t2%U!t2'!#?h2!wW2g02_<S;]!#?[%G!#?[0!tS8!#?[&;^!}c%3S;_!wt&_!wt&!}`9;]Q;^!}F-3S;`!s_&`!s_G8!sZ%a!sZ&a!|~&!sZ@9!sZ%b!sZ&bQ;L!sZD:!sZ%c!sZ&c!tjG;!sZ%d!sZ&d!{n0!sZ:<!sZ%!#C:%;e!t61!#;z2S;feQ;feg02`G!wu&F!wu1C!wu>!#7}227Q3_!s=6!+>S&!sB78Q3>!s=69Q;L!s=6:!sk9;Q2J!s=6<!sT%!#9Q32S;geQ;gQ9Pg02aVS;h!$9f%EQ;^Q9_g02bdS;iQ1zQ6aQ1}O4S;jO4S;kQ1MQ!sU3Q!sP&f!sP&lO4S;m!sP?\Q6!'|F&!$0x$S;n!$1>+47!$13%;oO3S;pQ4oO4S;qO4S;r!s}D;o!sp'1!sp-sO3S;t!sp&uO4S;v!spEs!sp&2Q!sk%wO3S;x!sk&yO4S;z!skEwQ1FQ3@O1S;{O3S;|!sf&!vI$~!sfE{!$4O0iO1S<0!uM&<1O3S<2!sx%<3O4S<4!sxD<!$5I'1Q!sp,5O3S<6!sp&7O4S<8!spE5!tj,!+$K$O1S<9O3S<:!sp&;O4S<<!spE9!vD$WO1S<=O3S<>!sf&?O4S<@!sfE!&?7$UO1S<AO3S<B!sf&CO4S<D!sfEA!sf$EO1S<EO3S<F!sf&GO4S<H!sfEEQ5!un$I!s^&JO4S<K!s^D59!wR,2\!v`'LO3S<M!sp&NO4S<O!tPEL!y>02[O1S<P!sx'QO3S<R!sx&SO4S<T!sxEQ!y>-!sp+UO3S<V!sp&WO4S<X!spEUQ6eO3S<Y!s^&ZO4S<[!#?[$<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<hO2S<iO2S<j!$9S%dQ1uQ3J!%KK&!%$J$`O2Q2A!$lM&!#qi\l!#^EN!%Ox+!#bPN!&}~&Q8L!#p^:!$;r'G!$;r~!$;r;!%S]$!&p}X!&{D$8J!&{:E!uT3O!$%m&1u!$ZM%;^!%QD$<k!%Pk%!xa%Q<k!x`,O2eg02d0S<l!sV$aO2eQ1zp-0g02e;S<m!zh&;jO3g02eXS<n!{1-g02fbS<o!sL-S<pO4Q!sv%<pO2n01!+$H$20101eQ;keQ9PQ;mQ<j!zQ,2I!tn+1`!%Rv%AO2S<q!$%>~!$%>3!#m&'!%XC,!$%IX!#ll$!%UG$!#j8C!#ou~!#ou-!uT+!%Z4%!zd+S<r!#oQU!uZ%!ws-s!#oFC!ze9dO2S<t!%Xm0<t!t$/uO2e!yk&6f!zc+Q!z^,lO3Q!zY0Q!zT,lO3S<v!zT,v!zT6m!zT%rQ<iQ!$Q,%!ts'1`Q;nO2S<wO2S<x!ze,;oO2S<y!|X&!sZ&;n!s>&zQ1!'57$2g?S<{!ti+5QQ<wO1S<|!$wu$4oO3S<}!$|LJ!#{9O5<Q5GO7S<~!y8,!$,9V!|'1!#s>$!v2$=0O3S=!y]+=2!z@J!si&oO2S=3O3S=4!#640!}+DQ!#LM$5BQ5JO2S=5!wy05D!tm&6O2S=7!zk,!t@%8!$k22!$y4&!'$8'2S=!#{Z/Q9PQ<zQ<}!$faf=0Q4eQ=!%$gBQ<z!$dG0g02h?S=:!ya+<wQ28!#5wl=2!#5BR=7!#52CS=;!#55~!#553=1!&D5$=<!#<v]!#55&=6!'l1%A!#}RES==!y4%g02iTS=>g02j?S=?!#RB'28O2S=@!zf$!&PA&@O2S=Ag02jYS=B!#QS%=?Q8r!$1N$k>S=!#b2'!s]+!$hb%!&NI'=DQ28Q2@!s?&!s|%EO<S=F!zja!$Fj$!&Jf'S=G!zm<=A!zm'O4!zo%S=HQ1=!}P&<wg02k`S=IQ1<f0O2S=!}p$KQ3ZQ=JQ24Q<w!um$8O1S=LO2S=M!}\$!'eK$g02lJS=N!su+Q!sp%!uu$OO2S=P!sp$OQ=MO2S=QO2S=RQ1MQ!s?+!t1%!v;%!'${$=Tg02m1S=UQ=PQ=Q!sR31If0!#]n%2@O1S=VO2S=WO2g02mZS=XQ=PO1Q=B!wU$IQ3Z!sY/!s4$!x>$XQ3Z!%nk%1i2_1y!sH$_!sN%S=Y!u,$O!x+&!uD%ZQ=MQ=Wg02n8S=[!sp&!s%/24!t;/!s19!sJ$!th$i!#a'$n^!s7%g02oAQ24!td&4O2i2`1m!s]$`i2a1n!s1$aS=\Q<wQ<w!tk&<wO2Q=LQ=Vg02oeS=]!zr&!s%%8rQ8r!tZ::~!sj&8rf0O!&}'&3S=^!z{&!zp%_OBS=`O<O6f0O4Q=TQ4QQ4SQ4HQ4JQ4NQ4OQ!'Qg%XO2S=aQ!'Q\+X!#]q$1uQ4A!#|C0S=b!'Pw%!'QG%X!'QG+!tV$LS=c!'QA/!sh0!sF$dQ4P!'Yg1=!'Q>'!'Zd+!'QD+=!tR3f!u0&1aO2S=g!u0,1aO2Q9K!sT1h!u$01a!u$5i!'SC0!u$4j!u$$!'^^/=k!sT'!'`J'Q7{!u$'5!u$3l!xG&!#3L2!%|7C!#?PW=1Q!$^;0!#N%?CQ7WQ=<!#>s'!#@s_5A!tIT5I!tI+S=m!$+UHS=n!|<'M!#Dy&]f0!%zB$=o!#@F%pf!%Jk$f1Q24Q=p!#4c%q!#E?,5Ef2!sJ%2Q5!#qb$=r!#:C3YS=sf0!#6%%<O2p,2spf:O3S=!&m6$Ui2b!'XJ$65!s7$bi2c!s7&6!s7$ci2d!s7&7!s7$di2e!s7&!%+|$ei2f!s7&!#Al$fi2g!s7%7!#8a$gi2h!s7&!%<M$hi2i!s7&2!s7$ii2j!s7&!#R7$ji2k3Hx!sf%kO2i2l2Hx!vc$l!#3?$O8!$-P2!#JW%!vb%u!#Jj-!#D#$v!#Hz,!#Ho&Q!#Hj0=uO1g030JS=wQ1]Q;!wY%O1!#Hy%O2O2e!#K11;pO4!#KY4q!#KY=qO3S=x!#KY'=x!#KY5r!#KY$vQ<h!#KY/<yO2S=yQ!#KN+sO2S=z!#KN1o!s>&{!u]8<yO1S=!#KI-=!#KIa!#K&g=4!#?O'~!#JiPsO2S>0O3S>1!#JiU!#J^-=8O2S>!yR'5D!t&&3!#JS5Q!#JD4={Q=!#JDh3Q4eQ>0!#JDB={!%1t1!#J?-y!#J?p~!#J?R>!#XKDS>4!#J?~!#J?44!#J?$>5!#J?f8!#J?N>6Q!#G8/yQ=JO2S>7!#G%,yQ=LO2S>8!#Fy,Q!#Ft+y!#DL$>9!#E}%>!zk$:O2S>;Q1MQ!s?+!sr%2@O2S><O2O2S>=Q=UQ>9Q>:!sM3=VO2S>>O2Q=XQ>9!#FP?!#F''=ZQ>8Q>>Q!#Es^=\Q<yQ<y!#E4&y!#E4&Q=_OBS>?!#D6'>=!#D65=aQ=bQ=cQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ!#@N~!#@N64!#?'S>5!#@N4!#?3K>@Q!#?31=o!#;2$>A!#?%/>A!xz&BO2O2Q!#>h7>CQ!#>S&!s+$b!s+$c!s+$d!s+$e!s+$!'kK$g!s+$!'iZ$i!s+$j!s+$k!#IN%!#=;<=v!#=0/sO2S>D!#:\,!#:Q9=vO1Q!#='%s!u[$!#='@t!#='6u!#='=uO3S>E!#=''>E!#='5v!#='$zQ<g!#='/=zO2S>F!#=',wO2S>G!#='1s!s>&H!uX9zO1S>I!#=',>J!#='~!#='I>!#`n'>K!#='P!ub$LO3S>M!#='a>3O2S>N!#=',!t&$O!#='H>HQ>J!#='f>0!v/$L!#='B>H!#='<=z!#='o>K!#='SN!#='EP!#='~!#='3>!#`D%>Q!#='e>3!#='OR!#='/=z!#='%S!#='+=z!#='%T!#='7=z!#='%U!#='&TO2S>VO2S>WQ1MQ!s?+!sr%!#7/$!+-K$>YQ=UQ>UQ>V!sM3!#='$Z!#='%U!#='LTQ>Z!#='b=zQ=z!#\~&z!#='1[!#='+Y!#='~!#='i>!#VST>Q!#='^\Q!#='5sO2S>]!#='0]!xz&^!#='=_!#='~!#='+>D!#='/wO2S>`!#:\,!#:Q9>D!#='+w!u[$!#='@x!#='6y!#='=yO3S>a!#='+a!#='5z!#='$~Q<f!#='/>GO2S>b!#=',{O2S>c!#='1w!s>&d!uX9GO1S>e!#='-f!#='~!#='JM!#=''g!#='P!ub$hO3S>i!#='bOO2S>j!#=',!t&$k!#='IdQ>f!#='gL!v/$h!#='Cd!#='<>G!#='pg!#='Sj!#='El!#='~!#='4M!#='%m!#='fO!#='On!#='/>G!#='%o!#='+>G!#='%p!#='7>G!#='%q!#='&pO2S>rO2S>sQ1MQ!s?+!sr%!#7/$t!#='$uQ=UQ>qQ>r!sM3!#='$v!#='%q!#='LpQ>v!#='b>GQ>G!#='%>G!#='1w!#='+u!#='~!#='jM!#='Tm!#='^xQ!#='5wO2S>y!#='0!#Y+&z!#='={!#='~!#=',`!#='/{O2S>|!#='-!#:Q9`!#='+{!u[$!#='@|!#='6}!#='=}O3S>}!#='+}!#='5~eQ9PQ<4Q<e!#='0cO2S>~!#='+<1O2S?0!#='1{!s>&1!uX9cO1S?2!#=',?3!#='~!#='Ji!#='&?4!#='O!ub%5O3S?6!#='bkO2S?!$4b,!t&%8!#='H?1Q?3!#='ghQ4eQ?5!#='B?1!#='=c!#='o?4!#='R?!$4NE?9!#='~!#='4i!#='$?:!#='fk!#='N?;!#='0c!#='$?<!#=',c!#='$?=!#='8c!#='$?>!#<C%?=O2S??O2S?@Q1MQ!s?+!sr%2@O2S?!zv$S?BQ=UQ?>Q??!sM3=VO2S?C!#='$?>!#='K?=Q?C!#='ccQ>c!#='&c!#='0?D!#=''?B!#='~!#='ji!#='S?:!#=']?EQ!#='5{O2S?F!#='/?F!xz&G!#='<?H!#='~!#=',|!#='-!#6\$I!#:\,!#:Q:|!#=''<1!u[$!#='?<2!#='5<3!#='<<3O3S?J!#=''?J!#='4<4!#='$8Q<d!#='/?0O2S?K!#=',5O2S?L!#='0<1!s>&M!uX8?0O1S?N!#='-O!#='~!#='I?!'A8&S?P!#='P!ub$QO3S?R!#='a?8O2S?S!#=',!t&$T!#='IMQ?O!#='f?5!v/$Q!#='CM!#='<?0!#='pP!#='SS!#='EU!#='~!#='3?6!#='%V!#='e?!$#:O?W!#='/?0!#='%X!#='+?0!#='%Y!#='7?0!#='%Z!#='&YO2S?[O2S?\Q1MQ!s?+!sr%!#7/$]!#='$^Q=UQ?ZQ?[!sM3!#='$_!#='%Z!#='LYQ?_!#='b?0Q?0!#='%?0!#='1!$DJ+?^!#='~!#='i!#J0$!#='PV!#='^aQ!#='4!#;,$b!#='0!-a-%?c!#='=d!#='~!#='+?I!#='/5O2S?e!#='-!#:Q9I!#='+5!u[$!#='@6!#='67!#='=7O3S?f!#='+f!#='58!#='$<Q<c!#='0!}k$g!#=',9O2S?h!#='15!s>&i!uX9LO1S?j!#='-k!#='~!#='JR!#=''l!#='P!ub$mO3S?n!#='bTO2S?o!#=',!t&$p!#='IiQ?k!#='gQ!v/$m!#='Ci!#='=L!#='pl!#='So!#='Eq!#='~!#='4R!#='%r!#='fT!#='Os!#='0L!#='%t!#=',L!#='%u!#='8L!#='%v!#='&uO2S?wO2S?xQ1MQ!s?+!sr%!#7/$y!#='$zQ=UQ?vQ?w!sM3!#='${!#='%v!#='LuQ?{!#='cLQ?L!#='&L!#='1|!#='+z!#='~!#='jR!#='Tr!#='^}Q!#='55O2S?~!#='0~!xz%@0!#='<@1!#='~!#=',e!#='/9O2S@2!#='-!#:Q9e!#='+9!u[$!#='@:!#='6;!#='=;O3S@3!#=''@3!#='5!#i+$<@Q<b!#='0hO2S@4!#=',=O2S@5!#='19!s>&6!uX9hO1S@7!#=',@8!#='~!#='Jn!#='&@9!#='P!ub$:O3S@;!#='bpO2S@<!#=',!t&$=!#='H@6Q@8!#='gmQ4eQ@:!#='B@6!#='=h!#='o@9!#='R@<!#='D@>!#='~!#='4n!#='$@?!#='fp!#='N@@!#='0h!#='$@A!#=',h!#='$@B!#='8h!#='$@C!#<C%@BO2S@DO2S@EQ1MQ!s?+!sr%!#7/$FO2O2S@GQ=UQ@CQ@D!sM3=VO2S@H!#='$@C!#='K@BQ@H!#='chQ?h!#='&h!#='0@I!#=''@G!#='~!#='jn!#='S@?!#=']@JQ!#='59O2S@K!#='/@K!xz&L!#='=M!#='~!#='+@2!#='/=O2S@N!#:\,!#:Q9@2!#='+=!u[$!#='@>!#='6?!#='=?O3S@O!#='+O!#='5@!#='$DQ<a!#='/@5O2S@P!#=',AO2S@Q!#='1=!s>&R!uX95O1S@S!#='-T!#='~!#='I@!'zm&S@U!#='P!ub$VO3S@W!#='a@!y<$X!#=',!t&$Y!#='IRQ@T!#='f@:!v/$V!#='CR!#='<@5!#='pU!#='SX!#='EZ!#='~!#='3@;!#='%[!#='e@=!#='O\!#='/@5!#='%]!#='+@5!#='%^!#='7@5!#='%_!#='&^O2S@`O2S@aQ1MQ!s?+!sr%!#7/$b!#='$cQ=UQ@_Q@`!sM3!#='$d!#='%_!#='L^Q@d!#='b@5Q@!,|@&@5!#='1e!#='+c!#='~!#='i!#J0$!#='P[!#='^fQ!#='5=O2S@g!#='0!-Cc$S@h!#='=i!#='~!#=',N!#='/AO2S@j!#='-!#:Q9N!#='+A!u[$!#='@B!#='6C!#='=CO3S@k!#='+k!#='5D!#='$HQ<`!#='0QO2S@l!#=',EO2S@m!#='1A!s>&n!uX9QO1S@o!#='-p!#='~!#='JW!#=''q!#='P!ub$rO3S@s!#='bYO2S@t!#=',!t&$u!#='InQ@p!#='gV!v/$r!#='Cn!#='=Q!#='pq!#='St!#='Ev!#='~!#='4W!#='%w!#='fY!#='Ox!#='0Q!#='%y!#=',Q!#='%z!#='8Q!#='%{!#='&zO2S@|O2S@}Q1MQ!s?+!sr%!#7/$~O2O2SA0Q=UQ@{Q@|!sM3=VO2SA1!#='%{!#='LzQA1!#='cQQ@Q!#='&Q!#='0A2!#=''A0!#='~!#='jW!#='Tw!#=']A3Q!#='5AO2SA4!#='/A4!xz%A5!#='<A6!#='~!#=',j!#='/EO2SA7!#='-!#:Q9j!#='+E!u[$!#='@F!#='6G!#='=GO3SA8!#=''A8!#='5H!#='$KQ<_!#='0mO2SA9!#='+59O2SA:!#='1E!s>&;!uX9mO1SA<!#=',A=!#='~!#='Js!#='&A>!#='O!ub%?O3SA@!#='buO2SAA!#='+!t&%B!#='HA;QA=!#='grQ4eQA?!#='BA;!#='=m!#='oA>!#='RAA!#='DAC!#='~!#='4s!#='$AD!#='fu!#='NAE!#='0m!#='$AF!#=',m!#='$AG!#='8m!#='$AH!#<C%AGO2SAIO2SAJQ1MQ!s?+!sr%!#7/$K!#='$LQ=UQAHQAI!sM3!#='$M!#='$AH!#='KAGQAM!#='cmQ@m!#='&m!#='1N!#='+L!#='~!#='js!#='SAD!#='^OQ!#='5EO2SAP!#='0P!xz&Q!#='=R!#='~!#='+A7!#='-!#6\$S!#:\,!#:Q9A7!#=''59!u[$!#='@I!#='6J!#='=JO3SAT!#='+T!#='5K!#='$OQ<^!#='/A:O2SAU!#='+<!}|$V!#='059!s>&W!uX9:O1SAX!#='-Y!#='~!#='IA!'&y&SAZ!#S0P!ub$[O3SA\!#='aABO2SA]!#='+!t&%^!#='IWQAY!#='fA?!v/$[!#='CW!#='<A:!#='pZ!#='S]!#='E_!#='~!#='3A@!#='%`!#='eAB!#='Oa!#='/A:!#='%b!#='+A:!#='%c!#='7A:!#='%d!#='&cO2SAeO2SAfQ1MQ!s?+!sr%!#7/$g!#='$hQ=UQAdQAe!sM3!#='$i!#='%d!#='LcQAi!#='bA:QA:!#='%A:!#='1j!#='+h!#='~!#='i!#J0$!#='P`!#='^kQ!#='4!#;,$l!#='0!-xi$SAm!#='=n!#='~!#=',S!#S0/!{U$o!#='-!#:Q9S!#S0+L!u[$!#='@M!#='6N!#='=NO3SA!&=f+A!&=f5<O!#='$TQ<]!#='0!|P$q!#=',QO2SAr!#S01L!s>&s!uX9VO1SAt!#='-u!#='~!#='J!'+O&SAv!#='P!ub$wO3SAx!#='b^O2SAy!#=',!t&$z!#='IsQAu!#='g[!v/$w!#='Cs!#='=V!#='pv!#='Sy!#='E{!#='~!#='4\!#='%|!#='f^!#='O}!#='0V!#='%~!#=',V!#='$B0!#='8V!#='$B1!#<C%B0O2SB2O2SB3Q1MQ!s?+!sr%2@O2SB4O!sG$5Q=UQB1QB2!sM3=VO2SB6!#='$B1!#='KB0QB6!#='cVQAV!#='&V!#='0B7!#=''B5!#='~!#='j\!#='T|!#=']B8Q!#='4<!yW$9!#='/B9!xz&:!#='<B;!#='~!#=',o!#='/QO2SB<!#='-!#:Q9o!#='+Q!u[$!#='@R!#='6S!#='=SO3SB=!#=''B=!#='5T!#='$XQ<\!#='0rO2SB>!#=',UO2SB?!#='1Q!s>&@!uX9rO1SBA!#=',BB!#='~!#='Jx!#='&BC!#='P!ub$DO3SBE!#='bzO2SBF!#=',!t&$G!#='HB@QBB!#='gwQ4eQBD!#='BB@!#='=r!#='oBC!#='RBF!#='DBH!#='~!#='4x!#='$BI!#='fz!#='NBJ!#='0r!#='$B!&Ge,Ar!#='%L!#='8r!#='%M!#='&!sS$NO2SBOQ1MQ!s?+!sr%!#7/$P!#='$QQ=UQBMQBN!sM3!#='$R!#='%M!#='LLQBR!#='crQAr!#='&r!#='1S!#='+Q!#='~!#='jx!#='SBI!#='^TQ!#='5QO2SBU!#='0U!xz&V!#='=W!#='~!#='+B<!#='/UO2SBX!#:\,!#:Q9B<!#='+U!u[$!#='@V!#='6W!#='=WO3SBY!#='+Y!#='5X!#='$[Q!'QB$!uJ,?O2SBZQ<q!#<p+U!,A6$B[!uE9?O1SB\!#<p-]!#<p~!#<pIBE!#<p'^Q<r!#<,TBGO2SB_Q<s!#;rD[QB]!#;rfBD!},$H!#;rC[!#;r<B?!#;rp^!#;rS_!#;rE`!#;r~!#;r3BE!#;r%a!#;reBG!#;rOb!#;r/B?!#;r%c!#;r+B?!#;r%d!#;r7B?!#;r%e!#;r&dO2SBfO2SBgQ1MQ!s?+!sr%!#5v$h!#;r$iQ=UQBeQBf!sM3!#;r$j!#;r%e!#;rLdQBj!#;rbB?QB?!#;r%B?!#;r1k!#;r+i!#;r~!#;ri!#Hw$!#;rPa!#;r^!uU'!#;r/UO2SBm!#;r0!$'}%Bn!#;r=o!#;r~!#;r,XO2Q<u!#;_%!#9@9X!#;_'6e!uH$!#;_@Y!#;_6Z!#;_=ZO3SB!#gi+B!#gi6[e!'\fCO4O4g030j!t4/5dQ9\!t7%O2SBqQ;jQ5dQBqQ;l!s/'q!s/'u!s/'y!s/'}!s/&<3!s/'7!s/';!s/'?!s/'C!s/'G!s/'J!s/'N!s/'S!s/'W!s/'ZQ4UQBq!+Q[FSBrO4SBseQBsg0329p,2fxQ1Og033KSBtQ26!s%~!s%+:{O1SB!1];+!s$\SBvQ5dQ1zQ1}!s/,4UQ1z!v-%SBw!s>$?Q9]O1Q7dQ9]Q7;O2!s<5!+Yy'!sf$!sA%!sk'xQ9`Q;AQBrp+03HQ5iQ5j!'E;,E!'E;;Q!0We&3FQ1pg034j!t8$qO1SB!y=$9]Q5q!&q1$!s4,!+p+%!s9'6d!sB-9!sP0:!s40;!s40<!s40=!s40>!s4/5r!t9,!-S6%!s4%9XQ6dQ6=Q5fO1O2SBz!sM,2J!sM'g0369QBzQ6=Q8y!-_z%!w&%!sx&F!-\\/!s%b2jO1!s$USB{!u[,A!u/+7GSB|Q9Xg038USB}Q2JQ76O2Q!s<$Q!s7&2!s726}!s7,!s+a6>!&vb,B~Q6BO!+lJ,SC0Q6F!s811Q6J!s812Q6M!s813Q6Q!s814Q6V!s815Q6Z!s816Q6k!s817Q6o!s818Q6t!s819!v2'x!#M8$!s@,:!s51;!s51<!s51=!wb&C6!zV-{!zd0|!s40}!s40~!zr,Z!s=,6!|R,9Y!s=-3!sb/64!s405!s406!s4+7;!s=-8!sK09O1Q4U!#39$3!s$aSC>Q5dg039cSC?g03:oSC@!'Bc%28QC=!'P7$C?Q!s=&Q!s=$<!s=3L!s=$;!s=259!s=$:!sT3E!s=$9!s=3A!s=$8!s=3=!s=$7!s=3!t&%6!s=35!s=$5!s=31!s=$4!s=2;{!s=$3!s=3w!s=$2!s=3s!s=$1!s=3o!s=$0!s=3nQ28QB~O4Q4UQC?!-shCCAQBuQ!'TE$!'jv'!'je'!'jT'!'jC'!'j2'!'iy'!'ih'!'iW'!'iF'!'i5'!'h|'!'hk'!'hZ'!'hI';?Q!'Ut27Q9y!'V35!''M%!sB88!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=85r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!xh962!s=93!s=94!s=95!s=96!s=9!z^96!zB96!zB&!'pUB!s$c!tF$iQ6a!s/'f!s/&;p!s/'t!s/'x!s/'|!s/&<2!s/'6!s/':!s/'>!s/'B!s/'F!s/'I!s/'M!s/'R!s/'V!s/'YQ4UQ;i!#4@DB!u<'!#K]$;iO2SCCQ!'T_$!uP%6f!#57%CO1O3QCB!sU&!s%&]Q1IO2SCDQ:~O2SCEQ9]O2SCFQ9_Q!s4$!s/$DQ:~Q9_!sV%Q6dQ2]O4!+zd$!-pZ'Q5dQ!s^EH!s^'7;!sYH;Q74O4!#bX$76!sYK0!sY+2!sYJ6{!sY'6}!sYKv!sY+x!sYKr!sY+t!sYKm!sY+o!sYKj!sY+k!sYKX!sY+Z!sYKT!sY+V!sYKO!sY+Q!sYKL!sY+M!sYKH!sY+J!sYKE!sY+F!sYK@!sY+B!sYJ3I!sY+>!}L&F!#DSG9SCGQ9NQ3iQ9\g03<;SCHQ4W!,#v$2SCI!t?$!s9+Q!sU$O4SCJO2Q1HQCIg03=JQ1OQBtQBvQ4oQBwQBxg03>QQ1m!#R2$g03?cSCKQ1IQ5iO2QBrO5Q!,%-&8QCJO3dQ4pg03@CSCLQ16f0O1Q16f1!/i~%HQ16f2O1f1f0!,-]'=If3f2O2!s/%!,9]$CM!#]A$!sI,!+T%$!s/$!,Up$!ss%3O1!sA$3!sV%SCNQC!t7'4O1!t$$!sB&g03@af2!tJ%f0n20!#[A&12!s-%0i2m2b!#]`$mi2n2b!/_L$!'>|&COQ!uM4CNpB112m!s+$!0\i$aSCPf0Q1<Q1oQ5QQ1mO1SC!$x|&1mO!,0J&=I!sK%!uO$Q1<QCQO2O3dO4i2o1!03O$of4f3!u+&LQ!/?4+Mg03AESCR!'t{%I!'t{0F!'yr>CSg03BPQCGO1SCT!wR%MQ1y!#_|%!2pJ$3CZg03DhQ9`g03F6O2QCT!#Nw$}O3SCU!sT$=Q20!wc%SCV!,,>%!0,+5!u#%G?SCW!#^s%GQCSQCGO4!/AD4!0-a%3!0-a&!s@%f0Q!,'s$!u5$HI!u5&XO2O1g03IQSCYQCS!s_$g03J^!sG&ZO!/H-$!#a{$!#c/%!u=$!vk,Q!vf+J!vf1G!vf@[Q!v\0!v1+!v$+L!v$8Q!u{+HQC[!u{:J!u{&H!u{:[Q!uq%QCYQC[!ss&!ub9Q!/E[H!1pT%3!1pT$SC\!/E^7!1pW$3!1pWD3N!y+%]!uv1!tg-!/P<1!wO1L!wO1I!wO@^!wO=!tN3!wF0JQC^!wF/C\!w/5^!w//^!s\&!w/3!u10M!u11J!u1@_QCTf1!u15!ve+O!yZBKQC_!yZ:!03M%3K!yZ11!uQ'_!uQ/_!ss&!uQ1!yRJ!1qU%3!1qU$SC`!yR8!1qX$3!1qXD3R!yR%a!yRJ!wA+O!wA1L!+'Z>CTf3!w>60f6f1O2Q!tK3!w;0N!t>&P!t>1M!xY@b!z%0`!wV+4!wV'b!wV/b!t6%!wV4!t}47!t}$!vV%S!yCBO!u-&Q!u-1N!u-@c!yu:!065%3O!yu15!uE'c!uE/!we&!uE0!ysJ!1t:%3!1t:$SCd!ys8S!ys%!1t=D3!1t=O!w219!w2-U!w2B!zR'T!w21Q!w2@e!y:0d!vs+8!vs'e!vs/e!t6%!vs2!tR-S!tR&U!tR1R!tR@f!x^:!08B%3S!x^19!ti'f!ti/f!sP%!ti-!x\J!1v8%3!1v8$SCg!x\8!1v;$3!1v;D3!1v;N!vV+U!vV&W!vV1T!#3V?!x#-g!v<+<Q!,Fl-X!sv1U!wN@h!vn/h!v2%!vn/3ip-0!v_5Y!v_&!2jc$SCi!tZ+=Q5Q!#sX$Cjg03KgSCkQ!s%L!sz%<|g03LoSClQ28Q3U!uD-V!uD7Q!/>4%!2YE,!#l6%mO2SCnO2O3Q=|Q!sv+24QCn!s|H!sq&8O2Q!ss%o!ss$>I!ss1o!ssG2@!sn-p!sn%e!sn1p!snG6I!sn-q!sn$?2!sn1q!t^Hv!sn-!-=8$?N!sn1r!t^HP!sn-s!sn%j!sn1s!snHU!sn-t!sn$@7!sn1t!snHY!sn-u!sn%S!sn1u!v>HH!sn-!-7v$@o!sn1v!t^Hn!sn-w!sn$A<!sn1w!snHs!sn-x!sn%X!sn1xg03MlSCyQ2J!syHwO8O2!s{+z!s{%t!s{1!ssL|!tn%z!sv+!-2q$BA!svY7!}-&{!sv+|!sv%\!svZ5!sv%|!sv&!ss$!#5>$SC}O2Q1Hp-0QC}!#6`&!#5+1!#6`'Y!#6`0!t?8!#6`'~QBy!#6`'~p+03WQCA!#<;+3g03O:!#6d7Z!#6d%X!#6d$D0!t^+>!t^0Z!t^1W!t^?D1!t^-D1!t,%!t^-p-0f0i2p1PpB012pf1!tf&!tL0CjQ!#7}RXQ<!#7$,!t|B!#7x'!xf$D2!#7h6D2!slH!#7h2D3!#7h6D3!ssG!#7h-D4!#7h6D4!snG!#7h-D5!#7h6D5!t^H!#7h,D6!#7h6D6!t^H!#7h,D7!#7h6D7!snH!#7h,D8!#7h6D8!snH!#7h,D9!#7h6D9!v>H!#7h,D:!#7h6D:!t^H!#7h,D;!#7h6D;!snH!#7h,D<!#7h6D<!#4~3!st=!#7c/D=!#7cF!ss=!#7c$D=!sv+>!#7cF!sv<!#7c%D>!sv+?!#7cF!sv=!#7c$D?!#7c5D@f0O6QD@QCOQ!#dG'rQCj!#d?&q!#d?2r!#d?+jO!#d?$!#d:$!#IQ%!3VC%qQ1ng03OY!s4%O2dO3QCjO3Q3qQ1=QCj!sS$!#7_2!22\%3!22\$SDA!#69'Af0!#68S[!#689Zp!#68DB!#687B!slH!#683C!#687C!ssG!#68/D!#687D!snG!#68/E!#687E!t^H!#68-F!#687F!t^H!#68-G!#687G!snH!#68-H!#687H!snH!#68-I!#687I!v>H!#68-J!#687J!t^H!#68-K!#687K!snH!#68-L!#687L!#3S3!st=!#680M!#68F!ss=!#68%M!sv+N!#68F!sv<!#68&N!sv+O!#68F!sv=!#68%O!#68,SDP!#6;%i2q1bpB012qf1Q1rf0O6!#5#4\!#5#%Z!#Z50@Q1r!#4}SZ!#4}9Yp!#4}DQ!#4}7Q!slH!#4}3R!#4}7R!ssG!#4}/S!#4}7S!snG!#4}/T!#4}7T!t^H!#4}-U!#4}7!w1H!#4}/V!#4}7V!snH!#4}-W!#4}7W!snH!#4}-X!#4}7X!v>H!#4}-Y!#4}7Y!t^H!#4}-Z!#4}7Z!snH!#4}-[!#4}7[!~@4!st=!#4}0\!#4}F!ss=!#4}%\!sv+]!#4}F!sv<!#4}&]!sv+^!#4}F!sv=!#4}%^!#4},!#4z%g03P<SD_!#g%F_!#5$%]!#5$%!#f~5^!#f~$\!#f~Da!#f~HfAQD_!tb>^!tb&\!#6d0BQ!3t>'!ts&tfB!-57%!tz']!tz%[!tz=0fD!#mo,`!u$AQDPQ9P!#UP&!#F=,Q1rQ!#92'!tZ&A!0%]$D`!t],\QDPp!#8~$!t^,SDa!ta3C!ta-!2RD5SDbO2SDcO2f0Q9PQD`QD!&y&&!sj+A!-2r$Dd!-2r$De!sD3VO2SDf!-2o$Dg!sD2!0U:$6w!0U:$DhO2SDiQ5QQ5gO1SDjO3SDk!sZ9|!sZ&lO2SDmQ5QQ2JO1SD!s;$o!sZ871!sZ&pO2SDq!t6$hO1SDrO3SDs!sZ95!sZ&tO2SDuQ5QQ1]!#ia+2iO1!$V{-O1SDvO3SDw!st81FQ2!t@$x!s|&yO2SDz!s|$!si&1SD{O3SD|!sd811Q!3k#$!sf&}O2SD~Q5Q!-T|%O3SE0O2SE1O2SE2O2SE3O2SE4O2SE5O2SE6!#NK%!vl1s!sv%E7O2SE8!t^$u!st%9!xi$eQE6!#N4%!yF%]!0T]$1=!ss%f0!xn$!#@Y%]QDdf9Q5TQ3i!$36$Q5TQ5dQ1yQE7!s/&Dh!s/'l!s/'p!s/'t!s/'y!s/&!0[S%J!tu$!s:01FQ1c!v-&!s\'!$f7$y!$;d6SE:!|y%O6!uO$gQE5!uO3V!uO2W!uO+\QDff9Q5V!uO-VQ!sy2kQE4g03PVSE;Q1=Q!{8%!#af']!#af0!#Dh7!#af&E<g03Q4SE=QC>QDh!t4$1QDjf=QDh!+Xi%=QDjO2SE>O6QDk!uC&Dj!u9/Dj!u9'QE>!xm&Dj!s=$eQ20fB!t&$f0O6i2r1ApB212r!uC$oQE3Q!u>&m!u>&E<Q!t_&l!t_'nf=QDl!t_,nO2SE?O6QDo!t_'n!t_0n!t_,?!t_'n!s=$!t_'l!t_%!tZ-sQE2!tZ'q!tZ4p!tZ&5Qg03R>Q5g!$gh'2O1SE@f=QDp!tq+E@!ww$!tI&qQE@!#VV'E@!ty0r!ty'g03R\Q5g!%-9~!%-9G:[!$yAG:[Q!-Up2!%-`P:]O2Q3ZQ:]!%CYD!#3]'E@!vQ$!x5'p!x54wQE1!x5'u!x54t!x5+QB{O1SEAf=QDt!w~,A!w~/uQEA!w~,A!w~0v!yy+!zS&v!tr,A!sE$!tr't!tr4|QE0!tr'z!tr4y!{]'{f=QDy!{],{O2SEBO6QD|!{]'{!tb0{!{],B!u:'{!s=$!tZ'y!tZ0!tQ&~!tQ4}!vE+!#8H%f=QD}!tX+!#8_+2SECO6QE0!t_&!s@+!tf/!#96,!tm'C!tm&!sV,!sK-!t{'}!t{/!${F0!u1&E8!u13E7!xP,1u!u/$E7!u/-!-W4&EDO6QE9!u,+!$sS$!u'0!#:C%!u%'D!u%+!$t#%!sG'!t}&E7!t}1QD`e!x\$aQD!&|f$!1\|D3\QDP!1Xo&!#7j5!#=^&p!1XpASEEO9!#>b&!1y8+3ZO2!1=x+3SEF!$G?$T3!tE$!#CU'2SEG!sd2!sD/Q2JO3SE!sC%!~+%!te%f0O2SEI!,vq$DxO2O2SEJ!~P,3:!sp0f!tR$!,L]%EK!,A9+!~d'5SELO2SEMO2SEN!%3b$h!1biM3[QEEO;g03UXSEO!s]I,3HLb!wG0\!sq$!wLSQ<w!#XY6[!#Lk:!#XY'!y]$JQ!+{e'!+l9$CKQ1@!sw7\!swDSEPO2SEQO2SER!x/%AO!1%q'gQ<wO2SES!t=I]!t=FTO2SE!%/f$2p!0o3%!0o0+!t=%V!t=I^!t=FWO2SEX!t=%!0p%/!0qN&!t2B_!t2FYO2SE!-Tp'!z@I!#^S%a!#^S9`!tEF[O2O3SE\!~r3`!~rW]O;!|k+!s+8f0Q=;Q<xeQ3qQ:~Q28!s+$!wn,!+n&$SE!&-,$pB012aSE_Q==Q2dQ=M!s=$eSE`QERg03VkSEaQ28Q!z?%bO6!t#1qQ!z4%E^!y<'!sy%!#A9+!%;LW!/ezb!15u$yQ1IQ8FQ=0O3SE!/=3H!s[%EcQ4|!-s%%g!#AUK!s+$!/e;&!/ds'54Q!/dO$;nO2SEd!%Nq'EdQ2@!-21$O!%CN4!/dW/PO!/dW3!w>%=M!w>'SEeeQ!s&$RQ!wn8!}e$E^!|m0!ws6!wv7!-zK&1Q97O4SEf!x-D!w{V:HQ4!/l`1!0jS%2SEg!/l`LEg!w}2SEh!yd`!tg%!%dU%>!t1&5?O3SEi!yr&j!yrOj!yr]!s+$Z!wp,!/km'0f1O2!/kf%!/l>'!$cp$2SEk!/l>,f!s8$lQ24Q1]f3!+py$Em!z\&n!z\,n!z\@!s+$Z!,2F+PBL!yp+fO!#}F%!zm/V!#3f&!z=-!zk:!#8A,f0!#CG'ag03XASEo!sD$5XQ1!,%-$LfV!#N/H!wa?!1;g'5;O3SEpQ4eQ!,70'!#M'D2d!+tf%dO2SEqQ=p!vR$!,5`+!//n1!t~d!,1G$!yg&p!u+&r!t~O=q!xT$q!u&&s!u#@O8!w\-=LO3!x$+O5!#<:Q]Q<|QEQO3SEt!#;Z2\!#;ZTO;Q!#DEX!t]&^!t]$UO3!#AP1!#DPJy!#jF/ET!#BFG!#uC1!#D]%!+tt'<y!#@{524QEW!#B5G!#vI2EuO2SEvO2SEw!#Dj6yO2SEx!tJCY!#BMG!tJ4!t'$z!#Dw;!sE${!tJC[!#BRG!tJ4|O2SE}!#E+>!t?:!#Ck/a!#CkE~!sVH!to3F0O2SF1!#EiS!zy&c!#El9b!u#EF!#qO$!#}A1F2!slH!u=43O2O3SF4!~,3!si-!#FaKF5!#FaE>4Q=y!#Fa7y!#Fa+F6!#Fa-F7Q>6Q2dQ>!+8J$eSF8QEwQ!#F\%uO2SF9!#Al5!{~$F6!#F\~!#F\b3O3SF:!#?hMF:!#F\voO2SF;!#>~'F;!#F\KR!#F\5!w>$>8!#F\'F<eQF<eQEwQ!wn8{!wn%!#F\U!#FLD!#DnmEi!wv&=!wvO=!#D`l!#D:'!#D1$Em!x#&>!x#,>!#D#\Q!#D#5{!}+'!#D#0!x67!#7<,!#D#-Q!#Cz0yQ=LfX!#Azd!#Cl%4!#AlNEqQ>A!#Cb~1IQ!,&j$!#CTP>BQ!#CILy!#CI&!wJ%!#CIO!#9r%_Q<|QEX!#9:$EvO3!#8J2^p!#CQ~!#CQ3!te&`!te$Z!te&z!#C\$!4L,SQ=z!#?f0y!#A2F!$9+,!#CW%!+{H'=z!#@g9|!#@gF!$:,-F?O2SF@O2SFA!#CR5=zO2SFB!tEBF0!#@=F!tE0CO2SFD!#CM:!tE%E!tEC3!#?EF!tE0FO2SFG!#CH=!t:;!#CN5cp!#AMDH!sVH!#A73I!s]G!uO0JO2SFK!#D$V!{P&e!#D'9d!u\FL!#D'7L!slH!ur4!$H,$!$BF1FM!ssG!v00N!#Ds$O!#3O2!sd-!#DsLP!#DsFPQ>F!#Ds6!yj$!#Ds&Q!#Ds/RQ>RQ2dQ>T!#Ds&SQFA!#Ds%!}R%T!#@'4!}G%FQ!#Ds~!#Dsa>0O3SFU!#?{NU!#DsvsO2SFV!#?r+V!#DsKT!#Ds4!w>%>T!#Ds+WeQ!s&$AQ!wn8E!wn%!#Ds~!#Dsi!wv%X!wvOX!#Ds~!x#%Y!x#,Y!#Ds\S!#Ds4!w`%>T!#Ds1!x68!#8g,!#Ds<=zQ=LfZ!#Dsj>1!#DsR]!#Ds~1IQ!,2Z$!#DsQ^!#DsL!,1|$3!wJ+!#DsRQE\Q=|QE}!#93$F@O3QE]!#D1a!#;b%b!#;b+E~!#;2&F1!t8&D!#DD$!4f,SQ>G!#;&0C!#A|F!$UZ,!#DD&!,&a&>G!#A^9F!#A^F!$V[-FZO2SF[O2SF\!#DD5>GO2SF]!tECJ!#@TF!tE0^O2SF_!#DD:!tE%`!tECN!#>iF!tE0aO2SFb!#DD=!t:;!#DJ;ep!#AlDc!sVH!#AV3d!s]G!#A@/e!sXG!v/0fO2SFg!#D|Y!|C&g!#E#9f!v9Fh!#E#7h!slH!vO4i!#E#7i!ssG!ve0!0\$$!$`G1Fj!snG!v{0k!#Eo$l!#Eo2!sd-!#EoLm!#EoFlQ>b!#Eo6!{=$!#Eo&n!#Eo/oQ>nQ2dQ>p!#Eo&pQF\!#Eo&!~}$q!#A#5!~r$Fn!#Eo~!#EobLO3SFr!#@wNr!#EovwO2SFs!#@n+s!#EoKV!#Eo5!w>$>!1}}+FteQ!s&$\Q!wn8`!wn%!#Eo~!#Eoj!wv$u!wvOu!#Eo~!x#%!,Xr+Fv!#Eo\U!#Eo5`!}+'!#Eo0!x67!#::,!#Eo<>GQ=Lf\!#EokM!#EoRy!#Eo~1IQ!,;F$!#EoQz!#EoL!,:h$3!wJ+!#EoSF4Q>IQFG!#93$F[O3QF5!#Eod!#<U%d!#<U+FH!#;}0FI!#;@&FK!tK&_!#F&$c!#9aRQ>c!#;=0^!#]8Gv!#F&3!#9q'c!#CD9a!#[/G!$to,F!}G$xO2SFy!#F&6cO2SFz!tECf!#B4G!tE/{O2SF|!#F&;!tE$}!tECk!#?lG!tE/~O2SG0!#F&>c!#F&G!#F02gp!#BuCG1!sVH!#B_2G2!s]G!#BI-G3!sXG!#B3-G4!t2H!vg-G5O2SG6!#Fb\!}6&i!#Fe9h!vnF7!#Fe6G7!slH!w+48!#Fe6G8!ssG!wB09!#Fe6G9!snG!wX0!%A7$!%$-1G:!t^H!wn/;O2O3SG<!#GU2!sd-!#GUKG=!#GUE?9Q>~!#GU7c!#GU+G>!#GU-G?Q?;Q2dQ?!+SP$eSG@QFy!#GU&wO2SGA!#Be5zQ2dQG>!#GU~!#GUbhO3SGB!#B]MGB!#GUv{O2SGC!#BT'GC!#GUKX!#GU5!w>$?=!#GU'GDeQGDeQFyQ!wn8}!wn%!#GU~!#GUj!wv$E!wvOE!#GU~!x#%F!x#,F!#GU\W!#GU5}!}+'!#GU0!x67!#;e,!#GU=cQ=Lf^!#GUki!#GUQ?F!#GU~1IQ!,Ep$!#GUP?G!#GUMc!#GU&!wJ%!#GUTOQ>eQFb!#93$FxO3QFP!#GUg!#=H%f!#GX,c!#GX1d!#<30Fe!#;S&Fg!t^&|!#Gh$e!#9tRQ?0!#D%0{!#EHF!%;h,!#Gh%!,>E'?0!#E&9~!#]$G!%<i,GGO2SGHO2SGI!#Gh5?0O2SGJ!tEBG5!#C:G!tE/KO2SGL!#Gh:!tE%M!tEC;!#@#G!tE/NO2SGO!#Gh=!t:;!#GnGip!#C~DP!sVH!#Ch3Q!s]G!#CR/R!sXG!#C</S!t2H!#B~-T!t2H!wG/UO2SGV!#HH_!~%&k!#HK9j!wKFW!#HK7W!slH!wa4X!#HK7X!ssG!ww0Y!#HK7Y!snG!x50Z!#HK7Z!t^H!xK/!%D[$!%IS1G[!t^H!xa/\!#I;$]!#I;2!sd-!#I;L^!#I;FUQ?K!#I;6!~;$!#I;&_!#I;/`Q?WQ2dQ?Y!#I;&aQGI!#I;%!#5{$!$i>5!#5p$G_!#I;~!#I;a?5O3SG!$n-NG!$n-v<!w:$!$n-+G!$n-LZ!#I;4!w>%?Y!#I;+eeQ!s&$IQ!wn8M!wn%!#I;~!#I;i!wv%f!wvOf!#I;~!x#%g!x#,g!#I;\Y!#I;4!w`%?Y!#I;1!x68!#=8,!#I;<?0Q=Lf`!#I;j!,WI'!#I;Kb!#I;~1IQ!,R$$!#I;Qc!#I;L!,QJ$3!wJ+!#I;TlQ?2QG0!#93$GHO3QFm!#I;j!#>;%h!#>;+G1!#=c0G2!#<~0G3!#<F0G4!#;f&G6!tq&L!#IN$g!#:/RQ?L!#;c0K!#G-GU!#IN3!,Jh&?L!#Fh9N!#FhG!%^I,GhO2SGiO2SGj!#IN6LO2SGk!tEC!#F[G!tE0lO2SGm!#IN;!tE$n!tEC\!#?JG!tE/oO2SGp!#IN>L!#INS!#IT2kp!#E/Dq!sVH!#Dq3r!s]G!#D[/s!sXG!#DE/t!t2H!#D/-u!t2H!#Cq-v!sXH!x#/wO2SGx!#J-b!~t&m!#J19l!x$Fy!#J17y!slH!x>4z!#J17z!ssG!xT0{!#J17{!snG!xj0|!#J17|!t^H!y$/}!#J17}!t^H!y>/!$A?$!%l^1G~!snH!yT-H0O2O3SH1!#Jy2!sd-!#JyKH2!#JyFqQ?g!#Jy7L!#Jy+H3!#Jy-H4Q?sQ2dQ?!+mV$eSH5QGj!#Jy&hO2SH6!#F15kQ2dQH3!#Jy~!#JybQO3SH7!#F%MH7!#Jyv5O2SH8!#Ex'H8!#JyK\!#Jy5!w>$?u!#Jy'H9eQH9eQGjQ!wn8n!wn%!#Jy~!#Jyj!wv$!$wCNH:!#Jy~!x#%!$wL+H;!#Jy\[!#Jy5n!}+'!#Jy0!x67!#>c,!#Jy=LQ=Lfb!#JykR!#JyR~!#Jy~1IQ!,_v$!#JyP@0!#JyML!#Jy&!wJ%!#JySG<Q?NQGO!#93$GiO3QG=!#Jym!#?-%j!#J|,P!#J|1Q!#J|1R!#J|1S!#<Y0G!&&I%NQGV!u+&m!#K4$i!#:BRQ?h!#;v0l!#HlGY!#K42!,Xq'?h!#HN9o!#HNG!&%g,H<O2SH=O2SH>!#K46hO2SH?!tECw!#DlG!tE/@O2SHA!#K4;!tE$B!tEBH0!#?]G!tE/CO2SHD!#K4>h!#K4Y!#K:2mp!#F8CHE!sVH!#Ez2HF!s]G!#Ed-HG!sXG!#EN-HH!t2H!#E8,HI!t2H!#Dz,HJ!sXH!#Dd-K!sXH!x_/LO2SHM!#Kle!#3g%o!#Ko9n!x]FN!#Ko6HN!slH!xs4O!#Ko6HO!ssG!y10P!#Ko6HP!snG!yG0Q!#Ko6HQ!t^H!y]/R!#Ko6HR!t^H!ys/S!#Ko6HS!snH!z1/!#8T$!&9O1HT!snH!zG/U!#L_$V!#L_2!sd-!#L_LW!#L_E@>Q@4!#L_7h!#L_,X!#L_/YQ@@Q2dQ@B!#L_&ZQH>!#L_%!#8y$[!#Go4!#8n$HX!#L_~!#L_bmO3SH\!#GgN\!#L_v9O2SH]!#G^+]!#L_K^!#L_4!w>%@B!#L_+^eQ!s&$>Q!wn8B!wn%!#L_~!#L_j!wv$_!wvO_!#L_~!x#%!-a0+H`!#L_\]!#L_4!w`%@B!#L_1!x68!#@6,!#L_=hQ=Lfd!#L_kn!#L_Q@K!#L_~1IQ!,oR$!#L_QL!#L_Mh!#L_%!wJ&!#L_T]Q?jQGp!#93$H=O3QG^!#L_p!#?y%l!#Lb,q!#Lb1r!#Lb1s!#Lb1t!#Lb1u!#<l0Gv!#<4&Gx!u?&A!#Lr$k!#:URQ@5!#<10@!#<1,!#iL<!&Mj+!#Lr&!,h`&@5!#J49!$|?-l!t#FSHaO2SHbO2SHc!#Lr5@5O2SHd!tECL!#GXG!tE/eO2SHf!#Lr:!tE%g!tEC!#E[G!tE0hO2SHi!#Lr=!t:;!s+P!td,op!#GADj!sVH!#G'3k!s]G!#Fm/l!sXG!#FW/m!t2H!#FA-n!t2H!#F'-o!sXH!#Em-p!sXH!#EW-q!u>H!y?/rO2SHs!#MRh!#4Z$41!#MU840p!y:Et!#MU7t!slH!yP4u!#MU7u!ssG!yf0v!#MU7v!snG!y|0w!#MU7w!t^H!z:/x!#MU7x!t^H!zP/y!#MU7y!snH!zf/z!#MU7z!snH!z|/!#vN$!&_~1H{!v>H!{:/|!#NE$!6Lg2!sd/!#NEL~!#NEFZQ@P!#NE6@5!#NE+I0!#NE-I1Q@\Q2dQ@!&/E$eSI2QHc!#NE&aO2SI3!#IU5dQ2dQI0!#NE~!#NEa@:O3SI4!#IMMI4!#NEv=O2SI5!#ID'I5!#NEK`!#NE5!w>$@!&3A'SI6eQI6eQHcQ!wn8g!wn%!#NE~!#NEi!wv%!#xvNI7!#NE~!x#%8!x#,8!#NE\_!#NE5g!}+'!#NE0!x67!#Aa,!#NE<@5Q=Lff!#NEj!--5'!#NEKg!#NE~1IQ!-$l$!#NEQh!#NEL!-$6$3!wJ+!#NESH1Q@7QHD!#93$HbO3QH2!#NEs!#NH%n!#@l+HE!#@<0HF!#?W0HG!#>w0HH!#>?0HI!#=_0HJ!#=#0HK!#<G&HM!uR&f!#NX$m!#:hRQ@Q!#<D0!%D$-!#k+<!&tT+!#NX&!,z5&@Q!#Kr9!%Bi-n!t#FSI9O2SI:O2SI;!#NX6QO2SI<!tECr!#GRG!tE/=O2SI>!#NX;!tE$?!tEC|!#@sG!tE/@O2SIA!#NX>Q!#NXe!#N^141p!#HJCIB!sVH!#H42IC!s]G!#Gv-ID!sXG!#G`-IE!t2H!#GJ,IF!t2H!#G4,IG!sXH!#Fv,IH!sXH!#F`,II!u>H!#FJ,IJ!t2H!yw/KO2SIL!#O8k!#O;%3!#O;92p!yoEM!#O;6IM!slH!z,4N!#O;6IN!ssG!zC0O!#O;6IO!snG!zY0P!#O;6IP!t^H!zo/Q!#O;6IQ!t^H!{,/R!#O;6IR!snH!{C/S!#O;6IS!snH!{Y/T!#O;6IT!v>H!{o/!'3S$!'0;1I!zIH!|,0VO2O3SIW!#P'2!sd-!#P'KIX!#P'FvQ@l!#P'7Q!#P',Y!#P'/ZQ@xQ2dQ@z!#P'&[QI;!#P'%!#;w$\!#K;4!#;l$IY!#P'~!#P'bVO3SI]!#K3N]!#P'vAO2SI^!#K&+^!#P'Kb!#P'4!w>%@z!#P'+_eQ!s&$;Q!wn8?!wn%!#P'~!#P'j!wv$`!wvO`!#P'~!x#%a!x#,a!#P'\a!#P'4!w`%@z!#P'1!x68!#C4,!#P'=QQ=Lfh!#P'kW!#P'QA4!#P'~1IQ!-;l$!#P'PA5!#P'MQ!#P'%!wJ&!#P'TVQ@SQHi!#93$I:O3QHW!#P'v!#A_%0!#P-,j!#A/0Hk!#@J0Hl!#?j0Hm!#?20Hn!#>R0Ho!#=r0Hp!#=:0Hq!#<Z&Hs!ue&>!#P>$o!#:{RQ@m!#<W0=!#<W+!#Mv=!'D|+!#P>%!-5H'@m!#LD8I!#xq,!#MX=!'E},IbO2SIcO2SId!#P>6!sJ$e!tECK!#G~G!tE/fO2SIg!#P>;!sJ$h!tECV!#@>G!tE/iO2SIj!#P>>m!#P>k!#PD23p!#ISDk!sVH!#I=3l!s]G!#I#/m!sXG!#Hi/n!t2H!#HS-o!t2H!#H=-p!sXH!#H#-q!sXH!#Gi-r!u>H!#GS-s!t2H!#G=-t!sXH!zW/uO2SIv!#Pvn!#6@%5!#Py94p!zLEw!#6p0!}+&w!slH!zb4x!#7U0!ss&x!ssG!zx0y!#850!sn&y!snG!{60z!#8m0!sn&z!t^H!{L/{!#9M0!sn&{!t^H!{b/|!#:,0!sn&|!snH!{x/}!#:e0!sn&}!snH!|6/~!#;E&!sn0~!v>H!|L-J!+Y'$!#Py1J0!t^H!|b-J1!sn$!'Z61J1!snH!|x-J2O2O3SJ!&Qo24!8SoUSJ4!#QiEACQA9!#Qi7m!#Qi+J5!#Qi-J6QAEQ2dQA!,^2$eSJ7QId!#Qi&bO2SJ8!#Ly5eQ2dQJ5!#Qi~!#QibrO3SJ9!#LqMJ9!#QivEO2SJ:!#Lh'J:!#QiKd!#Qi5!w>$AG!#Qi'J;eQJ;eQIdQ!wn8h!wn%!#Qi~!#Qij!wv$<!wvO<!#Qi~!x#%=!x#,=!#Qi\c!#Qi5h!}+'!#Qi0!x67!#D_,!#Qi=mQ=Lfj!#Qiks!#QiRP!#Qi~1IQ!-PR$!#QiQQ!#QiMm!#Qi&!wJ%!#QiT}Q@oQIA!#93$IcO3QH~!#Qiy!#BR%2!#BR+I!+'11I!+&L1I!+%l1I!+%41I!+$T1I!+#t1I!+#<1I!'~\1I!'}|'IL!ux&gO3p!#Nf0!#Q|IA:!#>J0f!'lM2!#Ob=!'o2-!#R+&!-JI&A:!#OF9i!t/42!t/HSJ>O2SJ?O2SJ@!#R45A:O2SJA!tMCu!tM43!tMJBO2SJC!#R<:!tM%D!tMBJ2!tM44!tMJEO2SJF!#RD=!tB;!s+b!tx,5!tx;!#J|+JG!sVH!#Jf2JH!s]G!#JP-JI!sXG!#J:-JJ!t2H!#I|,JK!t2H!#If,JL!sXH!#IP,JM!sXH!#I:,JN!u>H!#H|-O!t2H!#Hf-P!sXH!#HP-Q!{?4!s^=!{?1RO2SJS!#S+q!#7[%7!#S/96p!{1ET!#830!}w&T!slH!{G4U!#8p0!ss&!taH!{]0V!#9P0!sn&V!snG!{s0W!#:00!sn&W!t^H!|1/X!#:h0!sn&X!t^H!|G/Y!#;H0!sn&Y!snH!|]/Z!#<$0!sn&Z!snH!|s/[!#<`0!sn&[!v>H!}1/\!#=@&!sn0\!t^H!}G/!+'_$!#S/2]!snH!}]/!+'W$!+-?1J^!}s4!st=!}s1_O2O3SJ`!#T#2!8|%USJa!#T#F_QAU!#T#6A:!#T#,b!#T#/cQAaQ2dQAc!#T#&dQJ@!#T#%!#?=$e!#O74!#?2$Jb!#T#~!#T#aA?O3SJ!%crNJf!#T#u59O2SJ!%ci+Jg!#T#Kf!#T#4!w>%Ac!#T#+heQ!s&$@Q!wn8D!wn%!#T#~!#T#i!wv%i!wvOi!#T#~!x#%!/+z+Jj!#T#\e!#T#4!w`%Ac!#T#1!x68!#FB,!#T#<A:Q=Lfl!#T#j!-lo'!#T#Kl!#T#~1IQ!-gN$!#T#Qm!#T#L!-fp$3!wJ+!#T#SIWQA<QIj!#9;$J?O3QIX!#T#|!#CM%4!#T&,k!#Bu0Il!#B80Im!#AX0In!#@x0Io!#@@0Ip!#?`0Iq!#?$0Ir!#>H0Is!#=h0It!#=0&Iv!v3&C!#T:$3!#;IRQAV!#=,/!#Q_L!+CN$JB!#=,%!#T:&q!#;a&V!#P$8!#QAL!t/&E!#>6'kO2SJlO2SJm!#T:6VO2SJn!tMR5!tMCR!tM+oO2SJp!#T:;!tM$!utS6!tMC_!tM+rO2SJs!#T:>!tBJ7!tBB!s\%!s+b!t=F!#Le,t!sVH!#LO3u!s]G!#L9/v!u~H!#K{-w!t2H!#Ke-x!t2H!#KO-y!sXH!#K9-z!sXH!#J{-{!u>H!#Je-|!t2H!#JO-}!sXH!#J9-~!z\N!#I{/K0!s0+1O2SK2!#Tzt!#8V%9!#T}98p!{>DK3!#9-0!|+%K3!slH!{T3K4!#9k0!ss&4!ssG!{j/K5!#:K0!sn&5!snG!|$/K6!#;'0!sn&6!t^H!|>-K7!#;c0!sn&7!t^H!|T-K8!#<C0!sn&8!snH!|j-K9!#<{0!sn&9!snH!}$-K:!#=[0!sn&:!v>H!}>-K;!#>;0!sn&;!t^H!}T-K!+x_%!#T}0K<!snH!}j-K!+xW%!#T}0K=!~$4!st=!~$1!+xW$!+\>@!ss>!#:S$K!+xW'K?O2O3SK@!#Uu2!9JFUSKA!#UuF{QAq!#Uu7V!#Uu+KB!#Uu-KCQA}Q2dQB!$~}$eSKDQJm!#Uu&kO2SKE!#Q,5nQ2dQKB!#Uu~!#Uub[O3SKF!#P}MKF!$&vvLO2SKG!#Pt'KG!#UuKh!#Uu5!w>$B!%&~'SKHeQKHeQJmQ!wn8!t[$KB!#Uu~!#Uuj!wv$I!wvOI!$&v~!x#%!2KY'QKJ!#Uu\g!#Uu5q!}+'!#Uu0!x67!#G},!#Uu=VQ=Lfn!#Uuk\!#UuQB9!#Uu~1IQ!/$@$!#UuPB:!#UuMV!#Uu&!wJ%!#UuSJ!#R`$F!#9;$JlO3QJ4!#Uu~!#DH&6!#DH+JG!#Cp0JH!#C30JI!#BS0JJ!#As0JK!#A;0JL!#@[0JM!#?{0JN!#?C0JO!#>c0JP!#>'0JQ!#=K&JS!vF&p!#V0$!9k4SQAr!#=@?!#SX;!+q`%Jo!#=@%!#V0%!-z]'Ar!#S:a!t/'r!#>I'KO2SKLO2SKM!#V06rO2SKN!tMR7!tMBK1!tM+OO2SKP!#V0;!tM$Q!tMR8!tMC!,9x&SKRO2SKS!#V0>!tBJ9!tBB!s\R!#Vfx!t=<!#NN,T!sVH!#N83!t5H!#Mz/V!u~H!#Md-W!t2H!#MN-X!t2H!#M8-Y!sXH!#Lz-Z!sXH!#Ld-[!u>H!#LN-\!t2H!#L8-]!sXH!#Kz-^!z\N!#Kd0!#_g'K`!s0+aO2SKbO2SKc!#Vsu!#9T%;!#Vv9:p!{NEdO2SKe!#Vy5d!soH!{g4fO2SKg!#V|5f!svG!|$0hO2SKi!#W#5h!sqG!|A0jO2SKk!#W&5j!tdH!|Z/lO2SKm!#W,5l!tdH!|s/nO2SKo!#W05n!sqH!}4/pO2SKq!#W35p!sqH!}M/rO2SKs!#W65r!vJH!}f/tO2SKu!#W95t!tdH!~#/vO2SKw!#W<5v!sqH!~@/xO2SKy!#W?5x!~Y4!sw=!~Y1zO2SK{!#WBD!sv=!#WB%!,bP'K|O2SK}!,4]C!sy=!#=|&!,a[&SK~O2SL0!+-~3!si/!#X=J!#X:EBHQB>!#X:7r!#X:+L1!#X:-L2QBJQ2dQB!1?f$eSL3QKM!#X:%KKO2SL4!#SJ4!#Bw$L1!#X:~!#X:bwO3SL5!#SBML5!#X:vQO2SL6!#S9'L6!#X:Kj!#X:4!w>%BL!#X:'L7eQL7eQKMQ!wn8Q!wn%!#X:~!#X:j!wv$8!wvO8!#X:~!x#%9!x#,9!#X:\i!#X:4!w`%!sK-!#X:$!x68!#J/,!#X:=rQ=Lfp!#X:kx!#X:RU!#X:~1IQ!/CO$!#X:QV!#X:Mr!#X:%!wJ&!#X:T`QAtQJs!#98$KLO3QJa!#X:~!#Eg,8!#X=,!%qG1J!%pb1J!%p&1J!%oJ1J!%nj1J!%n21J!%mR1J!%lr1J|!#X=1}!#X=1~!#X=&!s6%K!$rZ$AtQK2!vY&P!#XM$7!#;lRQB?!#=P?!#Uu<!,J7$K!,X6+!#XM$Z!~[&B?!#UWb!t/&!$-0'L:O2SL;O2SL<!#XM5B?O2SL=!tMR9!tMCa!tM+>O2SL!t3$@!#XP8!tP%A!tPR:!tPC~!w$+!#XJ$SLB!#XM7!t?K;!t?B!s\S1!s\W!#Y'x!t=<!#P[+LC!sVH!#PB2LD!s]G!#P%-LE!u~H!#Oh,LF!t2H!#OO,LG!t2H!#O6,LH!sXH!#Nu,LI!sXH!#N\,L!xpH!#NC-LK!t2H!#N&,LL!sXH!#Mi,LM!z\N!#MP/L!,gB'L!#5D&SLP!s0+QO2SLRO2SLS!#Y5x!#:O%=!#Y89<p!{[E!$_/7LT!slH!{q4!$_/7L!taH!|/0!$_/7LV!snG!|E0!$_/7LW!t^H!|[/!$_/7LX!t^H!|q/!$_/7LY!snH!}//!$_/7LZ!snH!}E/!$_/7L[!v>H!}[/!$_/7L\!t^H!}q/!$_/7L]!snH!~//!$_/7L!#dJ4!st=!~E1_!#B4&!#<+>!ss=!#:p$L!#e8'L`O2!#XiD!sv<!#<F%L!#e~'La!sv%\!svZ!#=t$L!#@_&!ss$!#Y[1!sc-!#Y[n`QBZ!#Y[6B?!#Y[,!$af/LcQBbQ2dQBd!#Y[&dQL<!#Y[%!#D8$!$\v5!#D,$L!$af~!$afbBDO3SL!$afNL!$afv<UO2SL!$af+L!$afLl!#Y[4!w>%Bd!#Y[+heQ!s&$<Q!wn8A!wn%!#Y[~!#Y[i!wv%!$afNL!$af~!x#&!$af+L!$af]k!#Y[4!w`%Bd!#Y[1!x68!#K=,!#Y[<B?Q=Lfr!#Y[j!/e['!#Y[Km!#Y[~1IQ!/a8$!#Y[Qn!#Y[L!/`Z$3!wJ+!#Y[SK@QBAQKS!#92$L;O3QKAO;Q9P!#F%{:!#F%+KTO2SLkO3SLl!#EW+K!{+$mO3SLn!#Dx+KVO2SLoO3SLp!#DF+KWO2SLqO3SLr!#Cl+KXO2SLsO3SLt!#C:+KYO2SLuO3SLv!#B`+KZO2SLwO3SLx!#B-+K[O2SLyO3SLz!#AT+K\O2SL{O3SL|!#@z+K]O2SL}O3SL~!#@H+K^O2SM0O3SM1!#Z<,_O2SM2O3SM!#?4,K`O2SM4O3SM5!wV$bO3SM6!wY$?O3SM7!#<{29!#<{TSM8!:?i&QM7O1SM!,\a$ZQ1[p+04;QM7O3SM:Q1\QM7!:;/&SM;O2SM<O2g03YV!y&IM7QM8QM8f0g03Zb!u12!u6/!#?u+!u@,!uH3!uM,!uR,!uW,!u\,!ua&!#]R$3iQ1C!t9$O!7dr$C!t<$!s3-HPO2Q=D!-E/$!t5$!sP/P!s3-BC!s3&I!t>$!s3-S!s3/MCO2OPO>Q9PQM9QM<g03\GQ3c!{]%M7p+03Cg03]_SM=!s;&6QB?QL?Q!s7+5QArQKb!s7,3QAVQM4!s7,1QA:QM2!s7+L~Q@mQM0!s7,|Q@QQL}!s7,zQ@5QL{!s7,xQ?hQLy!s7,vQ?LQLw!s7,tQ?0QLu!s7,rQ>cQLs!s7,pQ>GQLq!s7,nQ=zQLo!s7,lQ<yQLm!s7'!s<%<wQLkg03_0!s6$!,fF%MQ!3L>4!#]F$Ke!#]r$O2!zB$`?SM>Q:~!#]d/LCO2SM?O2Q:~!,cG%!3LU'2O2SM@O2SMAQ3ZQM@QE^!#?:+f0Q28!#Dj&CO2O6Q=Rp+03Af2!/o|%!s^+=MO2SMB!-'t$!s<,!#@e$MCQ=UQMAQMB!sB-W!/oX$MA!/oXBM@QM!3Q;&!t|%D!3L5$Q!3IH,MC!/n`G!3GP%!#TK%2SMEQ4IQ!6|`%uQCm!#>L,000SMF!3GU0!s_%!3GZ3MG!3GZ/!sm0!sF$H!/p&5=nQ!3A~,?!3A~&<O3SMI!#:t,!/lySi2s!3A+%!#@7$si2t!s7&!3Bm$!/n#$kO!3A\$!/mC$!/mI%Q=;!#@=+E_QE`!yd&LkO2SMJ!#}G&TO2SMKO6SMLO8!ze&!33z1!ze,g!ze,Q!z`6DO2SMM!z`0y!xX&N!yD&F6!zV:D!zV$>;!zV2!s^'>8O2SMO!zV&!s<+!34k$MP!zV$NQMO!sB-!34`%MN!zVIMD!34`%!33],MP!zKHMEQMFQMGQ!y58>@Q>CQ!xxa!xm%!xbD>4!xb,F7QF8!xb'mO2SMQ!xb'UO2SMRO6SMS!xb,!2{Y0!xb,i!xbAEO2SMT!xb/=z!xb&U!xb'Q!xb:E!xb%W!xb2!s^'>!zZ$V!xb&!s<+!2|J$MW!xb$UQMV!sB-!2|?%MU!xbMTQ>ZQ!2{<,MW!xbg\Q>_!xb~!xb/P!xb-RQFS!xb'oO2SMX!xb'VO2SMYO6SMZ!xb,!2k80!xb,k!xbAFO2SM[!xb/>G!xb&\!xb'n!xb:F!xb%s!xb2!s^'>pO2SM]!xb&!s<+!2l%$M^!xb$\QM]!sB-!2kv%M\!xbMpQ>vQ!2js,M^!xbgxQ>{!xb~!xb/l!xb-oQFp!xb'qO2SM_!xb'WO2SM`O6SMa!xb+!2Zo1!xb,m!xbAGO2SMb!xb0c!xb&c!wP&G>!xb:G!xb$?@!xb2!s^'?=O2SM!5EZ%!s<,A!xb%e!xb$cQMd!sB-!2[U%Mc!xbL!2[U$!2ZR,Me!xbf?EQ?H!xb~!xb-?9!xb,G?QG@!xb'sO2SMf!xb'XO2SMgO6SMh!xb,!2JN0!xb,o!xbAHO2SMi!xb/?0!xb&j!xb'_!xb:H!xb%\!xb2!s^'?YO2SMk!xb&!s<+!2K?$Ml!xb$jQMk!sB-!2K4%Mj!xbMYQ?_Q!2J1,Ml!xbgaQ?d!xb~!xb/U!xb-`QGa!xb'uO2SM!$s#&K!vj$nO6SMo!xb,!2:,0!xb,q!xbAIO2SMp!xb0L!xb&q!wP&H3!xb:I!xb%x!xb2!s^'?!u+$r!xb&!s<+!2:v$Ms!xb$qQMr!sB-!2:k%Mq!xbMuQ?{Q!29h,Ms!xbg}Q@1!xb~!xb/q!xb,H4QH5!xb'wO2SMt!xb'ZO2SMuO6SMv!xb+!2%d1!xb,s!xbAJO2SMw!xb0h!xb&x!xb'X!xb:J!xb$@E!xb2!s^'@BO2SMy!xb&!s<+!2&U$Mz!xb$xQMy!sB-!2&J%Mx!xbL!2&J$!2%G,Mz!xbf@JQ@M!xb~!xb-@>!xb-YQHZ!xb'yO2SM{!xb'[O2SM|O6SM}!xb,!1qC0!xb,u!xbAKO2SM~!xb/@5!xb%N0!wP&I0!xb:K!xb%a!xb1!s^+@^O2SN1!xb%!s<,!1r4$N2Q=UQN0QN1!sB-!1r%%N0!xbM^Q@dQ!1p~,N2!xbgfQ@i!xb~!xb/Z!xb,I1QI2!xb'{O2SN3!xb'\O2SN4O6SN5!xb,!1`z0!xb,w!xbALO2SN6!xb0Q!xb&7!xb'Y!xb:L!xb%}!xb2!s^'@zO2SN8!xb&!s<+!1ak$N9!xb$7QN8!sB,!1a`&N7!xbMzQA1Q!1`],N9!xbfA3QA6!xb~!xb/v!xb-ZQI[!xb'}O2SN:!xb']O2SN;O6SN<!xb+!1PY1!xb,y!xbAMO2SN=!xb0m!xb&>!wP&J5!xb:M!xb$AJ!xb2!s^'AGO2SN?!xb&!s<+!1QJ$N@!xb$>QN?!sB-!1Q?%N>!xbL!1Q?$!1P<,N@!xbgOQAR!xb~!xb-AC!xb,J6QJ7!wf&M0O2SN!,Yc&K^O2SNBO6SNC!xb,!1@80!xb,{!xbANO2SND!xb/A:!xb&E!xb'b!xb:N!xb%f!xb2!s^'AcO2SNF!xb&!s<+!1A%$NG!xb$EQNF!sB-!1@v%NE!xbMcQAiQ!1?s,NG!xbgkQAn!xb~!xb/_!xb-cQJd!xb'!vD$H!xb'_O2SNIO6SNJ!xb,!1/o0!xb,}!xbAOO2SNK!xb0V!xb&L!wP&KB!xb:O!xb$B3!xb2!s^'B!zh$M!xb&!s<+!10`$NN!xb$LQN!sB/!10U%NL!xbL!10U$!1/R,NN!xbfB8QB;!xb~!xb/{!xb,KCQKD!xb'4O2SNO!xb'`O2SNPO6SNQ!xb+!0wN1!xb+L0!xbAPO2SNR!xb0r!xb&S!wP&L1!xb:P!xb%O!xb2!s^'BLO2SNT!xb&!s<+!0x?$NU!xb$SQNT!sB-!0x4%NS!xbMLQBRQ!0w1,NU!xbgTQBW!xb~!xb-BH!xb,L2QL3QK!'H+&KaO2SNVO6SNW!xW,!0h3&LB!xB-LS!x/,B?!x/&X!x/'!#7O:Q!x/%g!x/2!s^'BdO2SNY!x/&!s<+!0hT$NZ!x/$XQNY!sB-!0hI%NX!x/MdQBjQ!0gF,NZ!x/glQBo!x/~!x//`!x/-cQLdQL!%|D&L>O2SN[O6SN\O8O5Q9PQM:QM;g03`[SN]!$,'+!$$o&!s:/!$$r&!s:/!$$u&!s:/!$$x&!s:-!$${'!s:/!$$~&!s:/!$%%&!s:/!$%+&!s:/!$%/&!s:/!$%2&!s:/!$%5&!s:/!$%8&!s:/!$%;&!s:/!$%>&!s:,p!$%A+p+03?Q=;QML!$;J1Q1[!-LH7aoSN^Q!61E$!8FO%2fO4SN_Q!0AI$!s>$O2SN`!sL+Q1bQ1aO4SNaQ5dQ!s@/5gQ2XO4Q4UQN`O1SNbO3SNcO3SN!-ML%QN^QNaQNc!s5%g03cDSNe!s`%QNb!sL&!$;6c:[Q!-MbS!1Vf%fO2SNf!-McC2dQ5!-d1$e!t}e!-Mo-:[!1:r%2XO2O3SNg!u;O!-Mw$Nf!4Mo$Nh!u;D=MQ24!x$&2SNiO2eO7O5O5!yM,!$=p$MJQMKO6O9Q>4QMS!yx7!-6A3N^QN_QN!-6=%!xk-!s5%!xf/y!xfo!-6\ONf!-6\C!x[&y!x[h!-6h$!xEQ>BQ!x:F>8Q!x/6!-6w&MQQMR!x/%PQMZ!x/6!,uU4!x/+=z!x/0!s5&!x/-!s8%!x/j!,upPNf!,upC!x/%=z!x/iQ!x/V^!x/HT!x/6!,v3'MXQMY!x/%lQMa!x/6!,[m4!x/+>G!x/0!s5&!x/-!s8%!x/kM!x/Sy!x/G>G!x/im!x/Vz!x/Hp!x/6!,\K'M_QM`!x/$?9QMh!x/7c!x/=c!x/1c!x/4c!x/oi!x/R!,@bB!x/&c!x/h!,@n$!x/Q?G!x/G?=!x/7!,@}&MfQMg!x/%UQMo!x/6!+{;4!x/+?0!x/0!s5&!x/-!s8%!x/j!+{VPNf!+{VC!x/%?0!x/iV!x/Vc!x/HY!x/6!+{q'MmQMn!x/%qQMv!x/7L!x/=L!x/1L!x/4L!x/oR!x/S~!x/HL!x/ir!x/U@0!x/Hu!x/7!+]#&MtQMu!x/$@>QM}!x/7h!x/=h!x/1h!x/4h!x/on!x/R!+<4B!x/&h!x/h!+<@$!x/RL!x/G@B!x/7!+<O&M{QM|!x/%ZQN5!x/6!'q[4!x/+@5!x/0!s5&!x/-!s8%!x/j!'qvPNf!'qvC!x/%@5!x/i[!x/Vh!x/H^!x/6!'r9'N3QN4!x/%vQN<!x/7Q!x/=Q!x/1Q!x/4Q!x/oW!x/R!'MzB!x/&Q!x/iw!x/UA5!x/Hz!x/7!'N=&N:QN;!x/$ACQNC!x/7m!x/=m!x/1m!x/4m!x/os!x/SP!x/Hm!x/h!'$L$!x/RQ!x/GAG!x/7!'$[&NAQNB!x/%_QNJ!x/6!&X,4!x/+A:!x/0!s5&!x/-!s8%!x/j!&XHPNf!&XHC!x/%A:!x/i`!x/Vm!x/Hc!x/6!&Xc'NHQNI!x/%{QNQ!x/7V!x/=V!x/1V!x/4V!x/o\!x/R!&-ZB!x/&V!x/i|!x/UB:!x/GB0!x/7!&-u&NOQNP!x/$BHQNW!x/7r!x/=r!x/1r!x/4r!x/ox!x/SU!x/Hr!x/h!%Z[$!x/RV!x/HL!x/7!%Zj'cQNV!x/%`QN\!x/6!%+`4!x/+B?!x/0!s5&!x/-!s8%!x/j!%+{PNf!%+{C!x/%B?!x/ia!x/Vn!x/Hd!x/6!%,>+@QN[!x/$1!1gJ&1bQ=J!/Zs$=JQ5NO!$wM$dXSNjQLR!%+KP<Q<|QM?O3SNkQ=|QMMO3SNlQ>IQMTO3SNmQ>eQM[O3SNnQ?2QMbO3SNoQ?NQMiO3SNpQ?jQMpO3SNqQ@7QMwO3SNrQ@SQM~O3SNsQ@oQN6O3SNtQA<QN=O3SNuQAXQNDO3SNvQAtQNKO3SNwQBAQNRO3QB\f1QNjQNRQ!s<$!s4&KQ!sU$!s4&DQ!sn$!s4&=Q!t/$!s4&6Q!tH$!s4%M~Q!ta$!s4&wQ!tz$!s4&pQ!u;$!s4&iQ!uT$!s4&bQ!um$!s4&[Q!v-$!s4&TQ!vG$!s4&MQ!v`$!s4&?!v{'f1p+03@!5ER%5!s$?!yS$!$#2&M;e!/ea$i2u4HBT!1r/$u!s+%i2v3HBT!s3$v!s+-u!s+-!s>~!s>YQ9PQEFQENp+03W!s4$GQEMQ1IQEJg03efSNx!z|KEt!%R_2E!+}s-!/`C<!%R_2Ny!#yt$z!%Rb2Ny!svG!%Rb-N{!sq%|!%Re2N{!sqG!%Re-N}!sq%~!%Rh2N}!tdH!%Rh,O!,Jr$O1!%Rk2O0!tdH!%Rk,O2!sq%!%Rn3O2!sqH!%Rn,O4!sq%5!%Rq2O4!sqH!%Rq,O6!sq%7!%Rt2O6!vJH!%Rt,O8!sq%9!%Rw2O8!tdH!%Rw,O:!sq%;!%Rz2O:!sqH!%Rz,O<!sq%=!%R}2O!0WX$4Q8rQ5xO1SO!1a;-O?!t7HwO8SO@O!%S@'OA!%S@9!svJ|O8SOBO2QOA!sy+C!%SC9!syI71O8SODO2QOC!sy+!'O%$5xQB?!svT!%SC$O!&v|'OFQ!#4$'!w+>!w/&wO1SOG!w/,!w9/HQ!vi0I!vi;HQ!vA%I!sQ+!&MK$5wQAr!sN1!un$J!sN+K!ty&!tvA!ty&vO1SOL!ty7!u'/M!u'1!&N=$5vQAV!tX-M!u$&!%dm'OOQNxQO=Q5uQA:!tR9!tU&uO1SOP!tUA!t_/Q!t_1R!t7$;Q5tQ@mQO<!s5$9Q5sQ@QQO:!s5$7Q5rQ@5QO8!s5$5Q2>Q?hQO6!s5$3Q2=Q?LQO4!s5$1Q2<Q?0QO2QNxQN~Q2;Q>cQO0!s5$|Q2:Q>GQN}!s5$zQ29Q=zQN{QNxQEtQ28Q<yQNyQN!0\_%!1^i&<wQE!6Gw&EIQ3Zf0Q8r!1q;+SO!%sj$!2'A'!%7^+2SOT!1}/$OSO2SOU!$A`$!s;'!v:+O2SOVQ=UQOTQOU!sF,!$AJ+!sQ'1SOWO2g03gR!sS$T!1#6%OTO!0p|&!s=$O3eO3!$B??f1f!5e\%f1O2QOSQOWQ!5^JM=!6?>'!tk'Q=DO<!$C+'OV!2'LX!22;9!7:3-!25t%f!s<14Y!7::-!s2/!s41!#J8+!%WB8!01yV!5h3%fQ1IQ5eO2SO!/,=HOXQ7WQ!9=>'!5[G-k!%W4G!23n&!zZ-!yl-f2!%Vl3Tf!:B++3jQ!$;C$3UQ2@f<!{,$28!0#W3<O3O5f<f:O!%\D-!%>hUw3Hj!#Fp$wi2x2Hj!u:$xi2y1!s1%yg03h8!}6%OSO2e!2;f%=>Q1MQ!5nG-!7lO'OY!s>/5xO2SOZ!|v%!}B,!#45-[!s>/D!sV$\O2SO]!}7$YQOZQO[QO\Q!5o33Q!5o-5=D!{m8!scL5xQDx!%EF%!t[%^O<SO_O6!{i4!2>S3!zg\!9DGL4!7#2&!tj%!+Av&SOa!#S4<QO]f!2?O%!%]S%W!#TXd=1!7o\+:[Q!9CSU=pQ!$DJ$!9C<2!#Tn4!sW%<w!|,/!zN$O2O3e!wt&3~Q3Ug03i^SOb!#?l$1u!#:|'c!:@I&JO2SOdO2SO!~v$f!t'&OeQ3~g03k6SOgQ!sg&!{?/Q!s[%hO3e!sY&3~QEP!s=$Q!s=$O8!|+1@!{o$8!{j&i!{j%=!&-j$@!x/&jO2SOkQ=UQ=@QOiQ=AQOjQ=F!zn:!5o;%!zd&O^O<!zV]=G!xPA4|Q4eQO!2|%,!yv<k!yvv4!yv1!9AzT>A!yv's!yvJy!yv0=!6Q4$3eg03lFSOlQOdQ24QOc!y5'!#4t-!y{$n!sF$!sC&!#?I$oQOcO2SOpQCm!2J{Hg03mh!#3PT!::g+0Q19O1!8-D%!7k}&O6!x,<!{g&dQ!:Q\$3nL!%t5&!vC-WSOqg03niSOrQOd!u|$oQOm!s/$qQOf!}<,Oo!{{$O2O8O6SOs!|=,3UQOn!}G&t!|H%3~Q!|~18!|y+u!|y0Ny!|y&u!|y6!#:#,9O2SOv!s9$9!}1&w!#9u36IO2SOxQ2dQ6!#6J&yO2SOzQ=UQOvQOwQOxQOy!#9kL9Q6!5{Z%!t+&{!#9l;!sQ$O{!}|h!#9TF!9E`K!~NKz!~Nu>!#9F1!9DpT>]!~N'x!~NI=z!~N08rQ29O1SO|!#9N&!~Q,t!~4+2@O2SO}O2SO~!~L/=LO2SP0!{I$p!{I%P1O2SP2QCm!|0$!|E%tQP0QO}QP1!s;$s!|E,P0!|E/P3!|E1~!sz&4!|E:9!|E'P5!|E1{!sW%!s=$!|E>:O2SP6!s9$:!|E%P7!|E42vO2SP8Q2dQ2v!|E%P9O2SP:Q=UQP6QP7QP8QP9!|EM:Q2v!uz&!t+%;!|E<!sQ$P;!|E~!|E1!9FMK!|EJP:!|EvM!|E1!9EZT>y!|E'~!|EI>G!|E4:O1SP<!|E4P!|,,6IO2SP=O2SP>!#;k/|O2SP?Q3UQP!#C1%P@O2SPA!|E0P4QP?QP=QP@QOqQP3!|E-?!|E0B!|E0P>!sz&C!|E::!|E+D!|E1}!|E&D!|EA;O2SPE!s9$;!|E&F!#9d4PO2SPGQ2dQ6P!|E&HO2SPI!|E$EQPFQPGQPH!|EM;Q6P!#9d&!t+$J!|E<!sQ$PJ!|E~!|E0!9G7L!|EKI!|Evi!|E0!9FGU?F!|E&!9F52!|E<c!|E4;O1SPK!|E5C!#9d+vO2SPLO2SPM!|E/P<O2SPN!{I$A!{I&OO2SPP!|E1CQPNQPLQPO!|E$B!|E-N!|E0Q!|E1M!sz&R!|E:;!|E+S!|E0O!#:b$Q!s=$!|E>!u5$T!s9$<!|E&U!|E5UO2SPV!|E$U!|E&WO2SPX!|E$TQPUQPVQPW!|EM<Q6U!|E'!t+$Y!|E<!sQ$PY!|E~!|E1!9G|K!|EKX!|Eu?6!|E1!9G4T?b!|E'9!|EI?0!|E4<O1SPZ!|E5R!#9d+PO2SP[O2SP\!|E0KO2SP]!{I$P!{I&^O2SP_!|E1RQP]QP[QP^!|E$Q!|E-]!|E0`!|E1\!sz&a!|E:<!|E+b!|E1!s=%Q!s=$!|E>=O2SPc!s9$=!|E&d!|E5YO2SPe!|E$Y!|E&fO2SPg!|E$cQPdQPeQPf!|EM=Q6Y!|E'!t+$h!|E<!sQ$Ph!|E~!|E1!9HiK!|EKg!|EvR!|E1!9GyT?~!|E'>!|EJL!|E4=O1SPi!|E5a!|E,UO2SPjO2SPk!|E0ZO2SPl!{I$_!{I&!s'$n!|E1aQPlQPjQP!s;$P`!|E-l!|E0o!|E1k!sz&p!|E:=!|E+q!|E1!#L{%!s=$!|E>>O2SPr!s9$>!|E&s!#LJ4HO2SP!4<'$H!|E&uO2SPv!|E$rQPsQPtQPu!|EM>Q2H!#LJ&!t+$w!|E<!sQ$Pw!|E~!|E1!9@tK!|EKv!|Evn!|E1!9@4T@K!|E'R!|EJh!|E1s!|=5p!|=,YO2SP!y?$y!|=0iO2SPz!{A$!#^+%P{O2SP|!|=1pQPzQPxQP{!|=$o!|=-z!|=0}!|=1y!sz&~!|=:>!|='Q0!|=16!sW%!s=$!|==5rO2SQ1Q=?Q5r!|=%Q2!#9\4nO2SQ3Q2dQ6n!|=%Q4O2SQ5Q=UQQ1QQ2QQ3QQ4!#q0LrQ6n!#9\&!t+$6!|=;!sQ%Q6!|=~!|=1!9AaK!|=JQ5!|=u@;!|=1!9@qT@g!|='W!|=I@5!#9\25rO1SQ7!|E5~!#LB+HO2SQ8O2SQ9!|E/8sO2SQ:!{I$|!{I%Q;O2SQ<!|E1~QQ:QQ8QQ;!|E$}!|E,Q:!|E/Q=!|E0Q9!sz&>!|E95r!|E+?!|E18!|E&?!|EA!u5$@!|E$s!|E&A!|E5!sL$B!|E$s!|E&CO2SQD!|E$@QQAQQBQQC!|EMsQ6!#a|&!t+%E!|E<!sQ$QE!|E~!|E1!9BNK!|EKD!|EvW!|E1!9A^TA4!|E'\!|EJQ!|E4sO1SQF!|E4Q>!#9d+nO2SQGO2SQH!|E/Q7O2SQI!{I$<!{I&JO2SQK!|E0Q>QQIQQGQQJQOqQQ=!|E-I!|E0L!|E1H!sz&M!|E:s!|E+N!|E1!}C%Q!s=$!|E>tO2SQO!|E$t!|E&P!|E5wO2SQQ!|E$w!|E&RO2SQS!|E$OQQPQQQQQR!|EMtQ6!6mX&!t+%T!|E<!sQ$QT!|E~!|E1!9C;K!|EKS!|Evs!|E1!9BKTAP!|E'a!|EJm!|E4tO1SQU!|E5M!|E,sO2SQVO2SQW!|E0FO2SQX!{I$K!{I&YO2SQZ!|E1MQQXQQVQQY!|E$L!|E-X!|E0[!|E1W!sz&\!|E:t!|E+]!|E1<!|E&]!|EAuO2SQ^!|E$u!|E&_!|E5|O2SQ`!|E$|!|E&aO2SQb!|E$^QQ_QQ`QQa!|EMuQ6|!|E'!t+$c!|E<!sQ$Qc!|E~!|E1!9D$K!|EKb!|EuA@!|E1!9C8TAl!|E'f!|EIA:!|E0OP!|=5\QCyQOQ!|C,wO2SQ!z\$eO2SQf!|H0UO2SQ!su$!|;$O2SQhO2SQi!|H1\QQgQQeQQh!|H$[g040PSQjQQdQQg!|V-g!|V'3SQkO8!1JW%!|X+f!t2$!|U:u!|U+l!|U1!#i0%!s=$!|U>vO2SQm!|U$v!|U&n!|U471O2SQoQ2dQ7!$?I%QpO2SQq!|U$mQQnQQoQQp!|UMvQ7!7/Z&!t+%r!|U<!sQ$Qr!|U~!|U1!9D}K!|UKq!|Uv\!|U1!9D5TB9!|U'k!|UJV!|U1L!|U4!$T-%!|R'|O2SQsO2SQt!sZ$!|v+MQ!|i%uO2SQv!|P&!}$$x!|v/OPO2SQy!{j$i!sL&zO2SQ{!|v%g0423SQ|!|{$tQQyQQwQQz!|{$jQQsQQy!|s-y!|s-}!u&&QvQ!}k9u!}k+Q!}H%!}L5x!}L?v!}L+~!}L1O!}L&~!}LAwO2SR0!}L$w!}L%R1!}L55O2SR2!}L$5!}L%R3O2SR4Q=UQR0QR1QR2QR3!}LMwQ7!5&C&!t+%5!}L<!sQ$R5!}L~!}L1!9FqK!}LJR4!}Lvx!}L1!9F%TBU!}L'p!}LJr!}L1G!}L8H!|c+71O2SR6O2SR7!}L&!sG%!}`$R8!}`1H!}`%R9O2SR:!}:%R;O2SR!#N$%R=O2SR!$-P0LO2SR?!|3${!sL&@O2SR!$-P&!}h%R7QR?QR=QR@!}h&R6QR?!}h,R!$-V'3SRB!uF&R<Q!~]'!sn'8QQyQR;!~X'!~:'R:!~:9R9!~:7!~>4R>!~>?w!~>'RC!~>1K!sW%!s=$!~>2OZ!~-$x!~-&D!$^y%\Q2dQDx!}v&EO2SRFQ=UQOZQRDQO\QREQO_!};:!}2&!};hOa!{CAO`!|iLF!|iuBE!$7N0!9Cn&O`O!$-:TBm!|t&!|C%Dx!y}%!||EB?!||1>!||8?!||,5O2SRGO2SRH!||-?Q!}8%I!s:0!}8%J!}81?!}8&KO2SRL!|]&MO2SRN!s3&OO2SR!#}c%RQO2SRR!}E0!tL$S!{:$!$/P%RTO2!|R1HQRSQRQQRT!}B'GQRS!}B-S!}B+!|m'PQ!~/3I!~/$O!~/&!}i,N!}i4J!}i$M!}i4L!}i:K!}i;!}m5R!}m?x!}m+U!}m1F!}m&UO3ef1!zlI!$eCs!%1'&SR!9<JBg!}@2SRW!$e>+!tO9!szF!9[r0!$f+%!;lZ$4pQ4q!~'&!|h:!1ew$!$lX&!8$I'!$f''f0!357$SRX!|g/O:i2z2Hi!so$!<<q$5QEGeQ9PQEHQELg043UQEHQ:~!#A\0f0O2Q=?f0!xF$O!2N<&!$fj1Q8rf1O1O3g0440QOgQ!31O%1O!2+v%i2{1k!tr${g045G!s_$!9]|$!{V$!%'~%46Y!s@$f1!9^@%!y;^!wu-RW!$j5B!v{02df!#N?$!v{1Q!vs24!vm/!1oS'1yQ1~f;f1g047lf1QE:Q1|Q4pf0O5O2i2|2Hr!sZ$|!s+$0!1p7+i2}3Hm!&29$}!s+$oi2~4__r!$jN$~i305__rcEpB213!$pb$}i314HinvpB013!3;6$2n211100001012!s/$!'+6%oi323Hf!tO$32!sSE32H!v@$33!sRC!s+$!sx+0!sL-123000i341e!u-$4i354Hsok!s4$5i363Hfb!s3$6i373Hv!s3%7i385Hpin!v0$38i394Hsc0!s4$!1yh$=i3:3HfP!tq$:i3;3HfS!s3$;!tX+0!uR;<3_H!s3$3<!u,7!sS1=3HFf!sS$=!sSE>2_H!sR$>!sR?!xN$3?2P2!sR$?i3@3P2!s3%@!u5EA3P2!zA$3A!wb=i3B4RODF!vR$Bi3C4RODS!s4$Ci3D4Hstp!s4$Di3E5Hsda8!sy$Ei3F4Hsda!s4$F!t/+!t\6213Fi3G4Hdo!sb%Gi3H3Hd!y$$3H!u??213Hi3I3Ht!y0%Ii3J2H!s2%Ji3K3Htm!s3$Ki3L4Htt'!s4$Li3M4HS8!s4%Mi3N4Hsp!s4%Ni3O3Cml!tK$Oi3P6Celems!s6$P!vtEQ5Cbase!sU$Q!xXER3Cex!sS$R!sSES3Cst!sS$S!sS=i3T1a!uA$!%=%$!1zB$!|m%!<Pk%!ykA3!8XU$8i3U5Csta!t@%U!uqEV4Cop!sT%V!uCEW3Chm!sS$W!sSEX3Ch!wY%X!sSEY3CBC!sS$Y!sSEZ3CD!~]%Z!{l=!sS'[3CH!sS%[!sSC!s+$9!tNC!s+$:!x;?\1C!w[$\i3]3_H1!tL$]i3^2M!tX%^!uZE_2M!#5'$_!t^G!#4|D!sL$>!uRH;!sLH!t@H2=!w:?!zv'3>i3`2HD!s2$`!v:Ea4HPB'!sT$a!sTEb3HS!sS%b!w{?c3HL!#3U$ci3d2MF!sY$di3e3HAG!s3$e!sf+!|^<f3HR!{-%f!v>HE!v>=i3g2C!#6\$gi3h3C6!#8H$h!sY+0!t#>>i3i3C!#8{%i!tZH?!vjEj3C4!s3$3j!xG?!sS%k3C56!sS$k!tNH@!sLC!sF?!#6-&3]i3l4HAG!tu%l!wyCp!|LV1!tN<2!<`Y7i3m2H!y+%mi3n2F!s2%!3UN$`i3o2m!#3&$oi3p4reg!#:X$po").
Qed.

Goal True. idtac "pro_blk OK". exact I. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma loop2_WI : forall f a nc n,
  gen_codes_loop2 (Datatypes.S f) (WI a) t nc MC n =
    if n <=? MC then
      let len := arr_get DL n in
      if len =? 0 then gen_codes_loop2 f (WI a) t nc MC (n + 1)
      else
        let ncv := arr_get nc len in
        gen_codes_loop2 f (WI (arr_set a n (wrap16 (bi_reverse ncv len)))) t
                        (arr_set nc len (wrap16 (ncv + 1))) MC (n + 1)
    else WI a.
Proof using .
  intros. cbn [gen_codes_loop2]. rewrite bt_Len.
  destruct (n <=? MC); [|reflexivity]. cbv zeta.
  destruct (arr_get DL n =? 0); [reflexivity|]. unfold set_Code. rewrite bt_set_Freq. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma NCX_write : forall m nc l v b v',
  NCX m nc -> arr_len nc = 16 -> (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536) ->
  1 <= l <= 15 -> b = SP + 72 + 2 * l -> Z_to_le_bytes 2 v' = Z_to_le_bytes 2 v ->
  NCX (wbytes m (zw b) (Z_to_le_bytes 2 v')) (arr_set nc l (wrap16 v))
  /\ arr_len (arr_set nc l (wrap16 v)) = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get (arr_set nc l (wrap16 v)) i < 65536).
Proof using Hsp.
  intros m nc l v b v' Hnc Lnc Rnc Hl -> Ev. pose proof Hsp as Hsp'. split; [|split].
  - intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite Lnc.
    destruct (Z.eq_dec l j) as [<-|Hne].
    + replace ((0 <=? l) && (l <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite Z.eqb_refl, Ev.
      rewrite <- (SymExec.Z_to_le_bytes_mod 2 v). change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite <- wrap16_mod.
      apply cell_write_same; cbn; lia.
    + replace (l =? j) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
      apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact (Hnc j Hj).
  - rewrite arr_len_set. exact Lnc.
  - intros j Hj. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range' | exact (Rnc j Hj)].
Qed.

(* [comment removed for export] *)
Lemma NCX_other : forall m nc (b : Z) bs,
  NCX m nc -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (SP + 104 <= b \/ b + Z.of_nat (length bs) <= SP + 74) ->
  NCX (wbytes m (zw b) bs) nc.
Proof using Hsp.
  intros m nc b bs Hnc Hb Hbn Hd j Hj. pose proof Hsp as Hsp'.
  apply cell_write_other; try (cbn; lia). exact (Hnc j Hj).
Qed.

Lemma h_blk : forall regs m1 m a nc n,
  GI9 m1 m a nc -> LOC2 m1 -> HREGS regs n -> 0 <= n <= MC ->
  let len := arr_get DL n in
  if len =? 0 then
    exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x918)) : word) m s6u_rom)
                     (mkst R (if n =? MC then ((waddr! (AddrU.f_build_tree + 0x980)) : word) else ((waddr! (AddrU.f_build_tree + 0x918)) : word)) m s6u_rom)
      /\ HREGS R (n + 1)
      /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)
  else
    exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x918)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x954)) : word) m' s6u_rom)
      /\ RREGS R n len (arr_get nc len) 0
      /\ GI9 m1 m' a (arr_set nc len (wrap16 (arr_get nc len + 1)))
      /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb HS8 Hlen Hmc Hsp LDL RDL.
  intros regs m1 m a nc n HG HLOC HR0 Hn. pose proof HG as (HC & La & Hnc & Lnc & Rnc).
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as ((P22 & P2 & P11 & P12 & P13 & P14 & P15 & P29) & P10).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  assert (Vn : pb DL n = arr_get DL n) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  pose proof (Hlen n Hn) as Ln. cbv zeta.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. run_open 20%nat [false; true; false; false] [RVal (EVar 46)] HP9 [S; T; SP; E; MC; MC; 0; 0; 0; 0; NNC; 0; 0; 0; NT] a DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: dbg_left.
      exists R. split; [exact Hms|]. split; [unfold HREGS, IB; regsG HR Hfr | fr_weak Hfr].
    + run_open 20%nat [false; true; false; true] [RVal (EVar 46)] HP9 [S; T; SP; E; n; MC; 0; 0; 0; 0; NNC; 0; 0; 0; NT] a DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: dbg_left.
      exists R. split; [exact Hms|]. split; [unfold HREGS, IB; regsG HR Hfr | fr_weak Hfr].
  - set (len := arr_get DL n) in *.
    assert (Cl : cell s6u_segs m (SP + len * 2 ^ 1 + 72) 2 (arr_get nc len)).
    { replace (SP + len * 2 ^ 1 + 72) with (SP + 72 + 2 * len) by lia. apply Hnc. lia. }
    pose proof (Rnc len ltac:(lia)) as Rl.
    run_open 30%nat [false; false; false; false] [RVal (EVar 46); RVal (EVar 41)] HP9 [S; T; SP; E; n; MC; len; 0; 0; arr_get nc len; NNC; 0; 0; 0; NT] a DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    nf_in Hms. rewrite !Vn in Hms.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold RREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KOther] |]
    end.
    split; [exact La|].
    apply (NCX_write m nc len (arr_get nc len + 1)); [exact Hnc | exact Lnc | exact Rnc | lia | lia |].
    apply Z_to_le_bytes_eqm. nf. vfix. reflexivity.
Qed.

Goal True. idtac "h_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma r_blk : forall regs m n len code res,
  RREGS regs n len code res -> 0 <= n <= MC -> 1 <= len <= 15 -> 0 <= code < 65536 -> 0 <= res < 65536 ->
  let v := Z.lor (code mod 2 ^ 1) res in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x954)) : word) m s6u_rom)
                   (mkst R (if len =? 1 then ((waddr! (AddrU.f_build_tree + 0x96c)) : word) else ((waddr! (AddrU.f_build_tree + 0x954)) : word)) m s6u_rom)
    /\ (if len =? 1 then WREGS R n v else RREGS R n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DL DP HLb HP Hmc Hsp.
  intros regs m n len code res HRg Hn Hl Hc Hr. cbv zeta.
  pose proof Hsp as Hsp'. pose proof Htt as Htt'. pose proof Hmc as Hmc'. pose proof elems_range as He.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'.
  destruct HRg as ((P22 & P2 & P11 & P12 & P13 & P14 & P15 & P29) & P10 & P16 & P6 & P5 & P17).
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - subst len. run_open 20%nat [false] NoReads RP9 [S; T; SP; E; n; MC; 1; code; res; 0; NNC; 0; 0; 0; 0] (arr_make 1 0) DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    exists R. split; [exact Hms|]. split; [unfold WREGS, IB; regsG HR Hfr | fr_weak Hfr].
    all: rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia].
  - run_open 20%nat [true] NoReads RP9 [S; T; SP; E; n; MC; len; code; res; 0; NNC; 0; 0; 0; 0] (arr_make 1 0) DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    exists R. split; [exact Hms|]. split; [unfold RREGS, IB; regsG HR Hfr | fr_weak Hfr].
    all: rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia].
Qed.

Goal True. idtac "r_blk OK". exact I. Qed.

Lemma r_loop : forall k regs m n len code res,
  RREGS regs n len code res -> 0 <= n <= MC -> 1 <= len <= 15 -> len = Z.of_nat k ->
  0 <= code < 65536 -> 0 <= res < 2 ^ (16 - len) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x954)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x96c)) : word) m s6u_rom)
    /\ WREGS R n (brl code res len)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DL DP HLb HP Hmc Hsp.
  induction k as [|k IH]; intros regs m n len code res HRg Hn Hl Hk Hc Hr; [lia|].
  assert (Hp : 2 ^ (16 - len) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Hr' : 0 <= res < 65536) by (change 65536 with (2 * 2 ^ 15); lia).
  assert (Hv : 0 <= Z.lor (code mod 2 ^ 1) res < 2 ^ (16 - len)).
  { apply lor_bit_bound; [lia | exact Hr |]. apply (Z.le_lt_trans _ (2 ^ 0)); [lia|]. apply Z.pow_lt_mono_r; lia. }
  assert (Hv31 : Z.lor (code mod 2 ^ 1) res < 2 ^ 31).
  { apply (Z.lt_le_trans _ (2 ^ (16 - len))); [lia|]. apply Z.pow_le_mono_r; lia. }
  pose proof (r_blk regs m n len code res HRg Hn Hl Hc Hr') as HB. cbv zeta in HB.
  set (v := Z.lor (code mod 2 ^ 1) res) in *.
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HW1 & Hfr1). rewrite C1. rewrite brl_last by (subst v; lia).
    exists R1. split; [exact Hms1|]. split; [exact HW1 | exact Hfr1].
  - destruct HB as (R1 & Hms1 & HR1 & Hfr1).
    rewrite brl_step by (subst v; lia). fold v.
    destruct (IH R1 m n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1) HR1 Hn ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HW2 & Hfr2).
    { change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    { replace (16 - (len - 1)) with (16 - len + 1) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. }
    exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HW2|].
    intros r Hr0. rewrite (Hfr2 r Hr0). exact (Hfr1 r Hr0).
Qed.

Goal True. idtac "r_loop OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma w_blk : forall regs m1 m a nc n v,
  GI9 m1 m a nc -> WREGS regs n v -> 0 <= n <= MC -> 0 <= v < 65536 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x96c)) : word) m s6u_rom)
                      (mkst R (if n =? MC then ((waddr! (AddrU.f_build_tree + 0x980)) : word) else ((waddr! (AddrU.f_build_tree + 0x918)) : word)) m' s6u_rom)
    /\ HREGS R (n + 1)
    /\ GI9 m1 m' (arr_set a n (wrap16 v)) nc
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb HS8 Hmc Hsp LDL RDL.
  intros regs m1 m a nc n v HG HW Hn Hv. pose proof HG as (HC & La & Hnc & Lnc & Rnc). open_ciT HC.
  destruct HW as ((P22 & P2 & P11 & P12 & P13 & P14 & P15 & P29) & P10 & P16 & P7).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  destruct (Z.eqb_spec n MC) as [C1|C1].
  - subst n. run_open 20%nat [false; false] NoReads WP9 [S; T; SP; E; MC; MC; 0; 0; 0; v; NNC; 0; 0; 0; 0] a DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold HREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KFc MC] |]
    end.
    split; [rewrite arr_len_set; exact La|]. split; [| split; [exact Lnc | exact Rnc]].
    apply NCX_other; [exact Hnc | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia].
  - run_open 20%nat [false; true] NoReads WP9 [S; T; SP; E; n; MC; 0; 0; 0; v; NNC; 0; 0; 0; 0] a DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold HREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KFc n] |]
    end.
    split; [rewrite arr_len_set; exact La|]. split; [| split; [exact Lnc | exact Rnc]].
    apply NCX_other; [exact Hnc | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia].
Qed.

Goal True. idtac "w_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).
Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).
Local Ltac frc4 a b c d := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr), (c r Hr); exact (d r Hr).

Lemma loop_run : forall f n regs m1 m a nc,
  GI9 m1 m a nc -> LOC2 m1 -> HREGS regs n -> 0 <= n <= MC -> (Z.to_nat (MC - n) < f)%nat ->
  exists R m' a' nc',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x918)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x980)) : word) m' s6u_rom)
    /\ gen_codes_loop2 f (WI a) t nc MC n = WI a'
    /\ GI9 m1 m' a' nc'
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb HS8 Hlen Hmc Hsp LDL RDL.
  induction f as [|f IH]; intros n regs m1 m a nc HG HLOC HRn Hn Hf; [lia|].
  rewrite loop2_WI. replace (n <=? MC) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  pose proof (h_blk regs m1 m a nc n HG HLOC HRn Hn) as HB. cbv zeta in HB.
  pose proof (Hlen n Hn) as Ln.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HH1 & Hfr1).
    destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R1, m, a, nc. split; [exact Hms1|]. split; [reflexivity|]. split; [exact HG | exact Hfr1].
    + destruct (IH (n + 1) R1 m1 m a nc HG HLOC HH1 ltac:(lia) ltac:(lia)) as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & Hfr2).
      exists R2, m2, a2, nc2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact E2|]. split; [exact HG2 | frc2 Hfr2 Hfr1].
  - destruct HB as (R1 & m1' & Hms1 & HR1 & HG1 & Hfr1).
    set (len := arr_get DL n) in *.
    pose proof HG as (_ & _ & _ & Lnc & Rnc).
    pose proof (Rnc len ltac:(lia)) as Hncv.
    destruct (r_loop (Z.to_nat len) R1 m1' n len (arr_get nc len) 0 HR1 Hn ltac:(lia) ltac:(lia) Hncv
                ltac:(split; [lia | apply Z.pow_pos_nonneg; lia])) as (R2 & Hms2 & HW2 & Hfr2).
    assert (Hbr : 0 <= brl (arr_get nc len) 0 len < 65536).
    { pose proof (brl_bound (Z.to_nat len) (arr_get nc len) 0) as B. cbv zeta in B.
      rewrite Z2Nat.id in B by lia. change (2 ^ 16) with 65536 in B.
      apply B; [lia | lia |]. split; [lia|]. apply Z.pow_pos_nonneg; lia. }
    rewrite <- bi_reverse_brl in HW2, Hbr by lia.
    destruct (w_blk R2 m1 m1' a _ n _ HG1 HW2 Hn Hbr) as (R3 & m3 & Hms3 & HH3 & HG3 & Hfr3).
    destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R3, m3, (arr_set a MC (wrap16 (bi_reverse (arr_get nc len) len))), (arr_set nc len (wrap16 (arr_get nc len + 1))).
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [reflexivity|]. split; [exact HG3 | frc3 Hfr3 Hfr2 Hfr1].
    + destruct (IH (n + 1) R3 m1 m3 _ _ HG3 HLOC HH3 ltac:(lia) ltac:(lia)) as (R4 & m4 & a4 & nc4 & Hms4 & E4 & HG4 & Hfr4).
      exists R4, m4, a4, nc4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact E4|]. split; [exact HG4 | frc4 Hfr4 Hfr3 Hfr2 Hfr1].
Qed.

Goal True. idtac "loop_run OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma i_phase : forall regs m1 m FC,
  CI m1 m (WI FC) -> LOC2 m1 -> GCR regs ->
  exists R m' FC',
    gen_codes (WI FC) t MC = WI FC'
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x804)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x980)) : word) m' s6u_rom)
    /\ CI m1 m' (WI FC')
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb HS8 Hlen Hmc Hsp LDL RBC RDL.
  intros regs m1 m FC HC HLOC HR0.
  assert (LFC : arr_len FC = tsize t).
  { destruct HC as (HB & _). destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & HTL & _).
    pose proof (tree_lens_fc _ t HTL) as L. rewrite bt_tree_fc in L. exact L. }
  destruct (pro_blk regs m1 m FC HC HLOC LFC HR0) as (R1 & m' & Hms1 & HH1 & HG1 & Hfr1).
  destruct (loop_run (Datatypes.S (Z.to_nat MC)) 0 R1 m1 m' FC (NC BC) HG1 HLOC HH1 ltac:(lia) ltac:(lia))
    as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & Hfr2).
  exists R2, m2, a2.
  split.
  { unfold gen_codes. rewrite bt_bl_count. fold (NC BC).
    replace (Z.to_nat (MC + 1)) with (Datatypes.S (Z.to_nat MC)) by lia. exact E2. }
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact (proj1 HG2)|].
  split; [rewrite (Hfr2 2%bv eq_refl); destruct HH1 as ((_ & P2 & _) & _); exact P2|].
  frc2 Hfr2 Hfr1.
Qed.

Goal True. idtac "i_phase OK". exact I. Qed.

End PhaseI.
End Walk.
End FXG.
