                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_2c BuildTree6u_pq BuildTree6u_pq2 BuildTree6u_3 BuildTree6u_4 BuildTree6u_5 BuildTree6u_6 BuildTree6u_7 BuildTree6u_7b BuildTree6u_7c BuildTree6u_7d BuildTree6u_8 BuildTree6u_9 BuildTree6u_10.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_11 () := KReplay.lz_vm "#$4cC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3D6U=BuildTree6u_13FRMC9!suU2E16MemRel6mappedC56Stdlib6ZArith6BinInt1Z3sub!wI>Z02!ug25Logic2eq00C8!thU8PropExec4getrK!w6D!xK-!tM-4True01C!se@4BvWf!v\Z:SymEx2Expr2zw!uy83and00!wda4cell!yF`6Segs6u8s6u_segs!xW=addK!zz;3nat!|1/!sE7!w4B;bv_unsigned!yI:x00I!yIV6CatSim6msteps!z5cmkst!w8g7s6u_rom!~n<4bool!y7\9!z?%Tac6reg_in!wc<4lis!x'?!sF%1K!tvA2!tvZ7BitsLib3BRH!z:<2le!#3j?1!tKZ8DSLayout8dsl_SIZE!{e=pow!t4c=p_pending_buf!{K9or!~rc;sub_franges!{QW5Hoare6ret_ok!{PW8ZlibSpec6zmodel9TreeModel4toff!w%=mul!t>q5tsizeC!w/76eq_ind!~j`9u64_!w/$!zx>t!zx,5Lists7ListDef6Forall02I!x]Z!~@%8sideco!#9B^!so'c_denot!#3xc3mkEC!#8Z;appI!~'?!#5HeNoVals!#A~nstF!zYg6ZIface8arr_make!w1eF0'K!yVj5K!#@zc4expr02!t`k6!#5``<cell_read_at!~d88!~d%_r!}w<>pow_pos_nonnegI!#D|<0!sj<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6moduloI!sw5:ZM!s1';!s[%!vX$!#KA=!#=y$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PE!{U%!stC3Op2!#Ax>!u'$1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Ll72eq!#CVC1!t:A=!t:0C!y1<4fin!#PK<6of_nat!sF<9mod_small!t06;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#3c8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~E!#<o/!#=42na!~'I8!sJF5!|JE1!|JI3!sMI!t?F7!{^<!#Yv&2!#DB_3rdn!#V2eed!tvD1!#^d:?!s<26BvBase=bytes_le_to_Z!#?`c9symex_re!}u=4la!#40-!#Cr53!#GCB1!#FR`9scs!#FSi=!t`%_of_rev!#6V73and!u$\!t8,7pins_ok!#;'<prod00I!#C5i0K!t7A1!~IF3!}0E!sI7!#@9:!#<AD5Psatz06!sOK2!tLN!ug7!#@y+3!sD@1!t_K5!sOK7!vyE!#5NE4!#4Cevv!{Bd8vb_go!#N[Y!#Md2;LmatchModel8pb!#T9%!tqY7TreeMem8hv!sn&!toswb!t#]!#QM86Aextra_view_bound'!#RRm8stree_dl!yPe3vf!#5md8f!yQ'!#6_crg!sp$!#Yo`6region00K!smh!#;0a7flat_ok!#Yn<snd!t1a6sok!t0@fs!#<Ud8!wb&!xTe;!#@/$soundC<!{}^>!{}013FXG4Walk5stC1!{>e6NoDirs!y\a9sym_state01!#Zej3!sok1!|wbsentry!#A#[!vA5!#dXa3run!z]e!uK$!t_%!|a<6length!#d^=N00!#vV@5bv_eq!#3caregs_ok!#3Fb_reg!#7eechanged!soesr_pins!uMa5sr_i!#6Ybinv!v~d4s_pc!sia9mem!#MF_!v2+_logC!#3Fdzw_u!#]Z9x01!#fR;tra!xEc6sr_getC3!|k%7tactics<f_equal_help!z@d:!#}2$_sub".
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


Definition stC11 : cfg := CFG FB6 [] [EVar 35%nat] [AddrU.f_build_tree] [].
Definition VB11 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 64);
   (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64);
   (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)].
Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC11 VB11 fuel dirs rds pins pv FC DL HP DP BC.

Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m,
  FRM m regs0 -> mapped m (SP - 64) 272 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x980)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp
    /\ getr R 1 = getr regs0 1 /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9
    /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21
    /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
    /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_11 ()) [] "#-}vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1=Q1<g003LS1>Q!sv&8!sS%?O1pB1!tg%3np,2spf0f1O3g005=f1g006BS1@Q1@!sC$g006_S1A!tY11!s+'!tb&BO1S1CO1S1D!s7%E!s,%FO2S1GQ1AQ!tt%HO2Q!sr6!uD$IO1!s[%J!s,%K!tb$7=S1L!uE%7WS1Mf3g008YS1NQ15!sr$3O1g009<S1Og009XS1P!sA-O2dO3O2p,2raO3Q!sr$Q1Mf5Q!sh,!vz,QQ1OQ!sf&Q!sa&g00:;S1RQ1GO1S1S!te$;@S1Tg00;[S1Ug00<^S1Vf4g00=kS1WQ!uk&!vO2!vE$XO1S1Y!uc%O1S1ZO2S1[g00>HS1\Q!s%7g00>gS1]!sW%^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dg00?FS1eQ1;!u_33O1Q1OO3S1fO2O2O5Q1TQ1UQ1Vf4Q!u+62Q!t|%g!t|,hO2S1iQ1dQ!t08!x8$j!t3&k!t3H1!s%$!{h$lO1S1mO1S1nO1S1o!tA%pO2S1q!tA<1Q!{y%rO1S1s!tI&t!uVK!tA$u!uV,vO2S1w!t;<2Q!t6%xO1S1y!t;&z!u^K2!u^&{O1S1|!tC,}O2S1~!uX?rO1S20O1S2!x0&22!uXK{O1S23O1S24!t>&25O2S26!t>;!sS%7!t6&8!t6G20!uC+29O2S2:!uC<|O1S2;!t'&<!u;Hx!t',=O2S2>!t'<uO1S2?!t'&@!t'?JO1S2AO2S2B!st<mO1S2C!st&D!tyB:O1S2EO1S2FO2S2G!s|<gO1S2H!s|&I!|1N!#6m'2!u3$K!v4,LO2S2M!t@<YO1S2N!t@&O!yNJ2J!t-'O1S2PO2S2Q!t0<DO1S2R!t0&S!t0'!t,4!v=$TO2S2U!{S?C!tB%V!sv&W!sv%!s+$!s$4g00@0S2XQ!#;>%Tg00@JS2YQ1Vg00ANS2Zp,2fxf8!t3$;!u^-1!s+4!w5123!uy,!s$5S2[!to&\f6g00BPS2]O5Q!t>'0p,2raf6Q2]O5O3!w7$!#9t&0!ug'Q!si&^O2Q1Rp,2spO1O3S2_!sV3fO2S2`Q1Mf7!s3&a!s{5kO2S2b!sK&kO2!sH5tO2S2c!sH&t!sH7zO2S2d!sH&z!sH622O2S2e!sH%22!sH78O2S2f!sH&8!sH7<O2S2g!sH&<!sH7@O2S2h!sH&@!sH7DO2S2i!sH&D!sH7IO2S2j!sH&I!sH7OO2S2k!sH&O!sH7SO2S2l!sH&S!sH7WO2S2m!sH&W!sH%6Q15O1S2nQ1Lg00C\S2og00D<S2pf0g00EDS2qQ2nQ1fQ!s/%2^!s/&1k!s/'t!s/'z!sJ'2!s/'8!s/'<!s/'@!s/'D!s/'I!s/'O!s/'S!s/'Wg00EdS2rQ2nO1O3!s$=S2s!|u$FDS2tO3S2u!us,2f1O2S2vQ1Mf:f1O2O3!#E4$i201rpB1120!}n9!s$'i211RpB0121O2f3!#3;%6Q1[!#3$+2a!#4`07Q!#?h18Q!#?R47Q!#>r18Q!#>T47Q!#>&18Q!#=d47Q!#=218Q!#<l47Q!#<?18Q!#<%47Q!#;_18Q!#;I47Q!#;#18Q!#:i47Q!#:V18Q!#:@47Q!#9}18Q!#9g47Q!#9018Q!#8r47Q!#8K18Q!#8517Q!#7z18Q!#7_@!t',8!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=38!x=39!x=@Q!#<o,Q2YQ1V!#;M'<Q2\f:Q!#;a6:!#;a,!#;7-!#;,$;Q1f!#6l0!#:x$;!#;,%w!sA0c!sA&!#:q1!#:g$;!#:g3!#:]$;!#:]3!#:S$;!#:S3!#:I$;!#:I3!#:?$;!#:?3!#:5$;!#:53!#:'$;!#:'3!#9y$;!#9y3!#9o$;!#9o3!#9e$;!#9e&2nQ!#7='!#74$>!#74-!#7/F!#7&'0!xq&:!}M02w!yY1;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F3;!}F3<!}FA!t%+<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn3<!wn3=!wn>!#64=@Q2\f>!#647>!#64??!#J;%x!#674?!#67%y!#674?!#J7%z!#6:4?!#J0%{!#6=4?!#J%%|!#6@4?!#Iz%}!#6C4?!#Is%~!#6F4?!#Il$30!#6I4?!#Ie$31!#6L4?!#I^$3!#6O5?!#IW$33!#6R4?!#IP$34!#6U4?!#II$35!#6X7B!#6Xc>!}J02z!y{1?!}C3@!wH%36!sN4!}F1@!wU%37!sN3!}I2@!wb%38!sN4:!sN3<O2S39!sN4>!sN3!w|$:!sN4B!sN3!x1$;!sN4G!sN3!x>$<!sN4M!sN3!xK$=!sN4Q!sN3!xX$>!}^-?!}^3@!xb&?!}a:!t,+@!we3A!we&@!tU1@!we3A!we&A!sN3!we2A!we&B!sN4:!sN3!we$C!sN4>!sN3!we$D!sN4B!sN3!we$E!sN4G!sN3!we$F!sN4M!sN3!we$G!sN4Q!sN3!we$H!we-@!we3A!we&I!we7!#6F=DQ2\fB!#6F7B!#6F?C!#ET9C!#YN3!#6@$C!#EQ9C!y4&J!#6=4C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET<F!#5zcB!|u03J!y[1C!|k3D!#?r5C!|h3D!#?r5C!|e3D!#?r5C!|b3D!#?r5C!|_3D!#?r5C!|\3D!#?r5C!|Y3D!#?r5C!|V3D!#?r2C!|S3D!#?r;!s},D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx3D!vx3E!vx:!#4H=HQ2\fF!#4H7F!#4H?G!#4H9G!#4H9G!#4H9G!#Rs9G!#:F%K!#4H4G!#4H9G!#4H9G!#4H9G!#4H9G!#4H9G!#4H9G!#4H9G!#4H<J!#4HcF!|003K!yS1G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%3G!|%3H!|%;!s{+H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ3H!vQ3I!vQ8!#3R=LQ2\fJ!#3R7J!#3R?K!#3R9K!#3R9K!#3R9K!#3R9K!#@q9K!#Fb%L!#3R4K!#3R9K!#3R9K!#3R9K!#3R9K!#3R9K!#3R9K!#3R<N!#3RcJ!{a03L!yQ1K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z3K!{Z3L!{Z9!sy+L!v&3M!v&6L!v&3M!v&6L!v&3M!v&6L!v&3M!v&6L!v&3M!v&6L!v&3M!v&3L!v&3M!v&6!~\>PQ2\fN!~\8N!~\@O!~\:O!~\:O!~\:O!~\:O!~\:O!#?,9O!#R0%M!~\5O!~\:O!~\:O!~\:O!~\:O!~\:O!~\=R!~\dN!{:03M!yO1O!{33P!{36O!{33P!{36O!{33P!{36O!{33P!{36O!{33P!{33O!{33P!{37!sw+P!u[3Q!u[6P!u[3Q!u[6P!u[3Q!u[6P!u[3Q!u[6P!u[3Q!u[3P!u[3Q!u[4!}f>TQ2\fR!}f8R!}f@S!}f:S!}f:S!}f:S!}f:S!}f:S!}f:S!#=A9S!#\`%N!}f5S!}f:S!}f:S!}f:S!}f:S!}f=V!}fdR!zk03N!yM1S!zd3T!zd6S!zd3T!zd6S!zd3T!zd6S!zd3T!zd3S!zd3T!zd5!su+T!u43U!u46T!u43U!u46T!u43U!u46T!u43U!u43T!u43U!u42!|p>XQ2\fV!|p8V!|p@W!|p:W!|p:W!|p:W!|p:W!|p:W!|p:W!|p:W!#;U9W!#fB%O!|p5W!|p:W!|p:W!|p:W!|p=Z!|pdV!zD03O!yK1W!z=3X!z=6W!z=3X!z=6W!z=3X!z=3W!z=3X!z=3!ss+X!te3Y!te6X!te3Y!te6X!te3Y!te3X!te3Y!te0!{z>\Q2\fZ!{z8Z!{z@[!{z:[!{z:[!{z:[!{z:[!{z:[!{z:[!{z:[!{z:[!#9i9[!wl$S3P!{z5[!{z:[!{z:[!{z=^!{zdZ!yu03P!yI1[!yn3\!yn6[!yn3\!yn3[!yn3\!yn1!sq+\!t>3]!t>6\!t>3]!t>3\!t>3]!t>-!{+>`Q2\f^!{+8^!{+@_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!#7}9_!w]$S3Q!{+5_!{+:_!{+=b!{+d^!yN03Q!yG1_!yG3`!yG3_!yG3`!yG/!so+`!so3a!so3`!so3a!so+!z6>dQ2\fb!z68b!z6@c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!#699c!wN$S3R!z65c!z6=f!z6db!y#03R!xx-c!xx3d!xx+p,3HLbg00Fdp,1Fp,1Sp,1pp,3PBLO4!u8$Tg00GgS3Sg00HCS3Tp,1!uY$UQ3SQ1Wp,1!sA$aO2S3Vg00IjS3WQ1Q!$]=&1Q!$_j$S3XO1S3YO2S3ZO2O2S3[!t0%Q3SQ3Tg00JGS3\p,1pO1O2!t,%Q!s7'!tc&2S3]Q!sf%!tj%K!tV$3VQ!s`13]!tv%!sM+oS3^p,1F!u%&Q1AQ24!sT$1j!ws%!sF4!$`v-!$^+%o!$]k%3_!$]x'2Q1Q!sgA1Q!sU1A!$kQ$3`O3!sZ'!u\23!xY,S3a!}g>iQ2\fg!}g8g!}g@h!}g:h!}g:h!}g:h!}g:h!}g:h!}g:h!}g:h!}g:h!}g:h!}g:h!}g:h!#8t9h!}d=k!}d^3[Q3ap,3Hsp!yH$SQ1K!$cU$2S3bQ3S!s3$!{G$S3cO2p,4Hretg00M9!$wC$1p,3Htt!sd'!$e|-D!$eJ'3dg00N:S3ep,1tO1O2S3f!sY'WQ!s='g00OMS3gQ3`g00OjS3h!sV'O2!$jz6!s/%!$rf'!t>,i!#:<$!t`&3O1Q!sq,!}E$!s4&!~s'!$kt-I!sq1jO2S3k!{a%lO2g00Q>S3mQ!$_1$m!zv$!s3$UQ1Vfm!$^A-f0O2O5i221b!w:$2fe!{r%iO6!sV&l!sV/!vp%2S3nO5g00QZS3o!w+&!uD&3TQ3nO2S3pg00RaS3qQ3nQ!#56%HO2S3rO2S3sO2Q3oQ1Mfo!$i%&j!${j,jO2dO3S3tO2S3u!t'/!#7V%uO2S3vO2Q3qQ3vQ3r!wG$!sx%p!sx's!sx-s!sx&wO2S3x!sx6xO2S3y!sx&y!sx1q!sx'y!sx-y!sx&zO2S3{!sx6{O2S3|!sx&|!sx1r!sx&21!sx,2!%#;$S3}O2S3~!sx6~O2S40!sx%40!sx1s!sx'7!sx-7!sx%41O2S42!sx542O2S43!sx&3!sx1t!sx';!sx-;!sx&4O2S45!sx65O2S46!sx&6!sx1u!sx'?!sx-?!sx&7O2S48!sx68O2S49!sx&9!sx1v!sx'C!sx-C!sx&:O2S4;!sx6;O2S4<!sx&<!sx1w!sx'H!sx-H!sx&=O2S4>!sx6>O2S4?!sx&?!sx1x!sx'N!sx-N!sx&@O2S4A!sx6AO2S4B!sx&B!sx1y!sx'R!sx-R!sx&CO2S4D!sx6DO2S4E!sx&E!sx1z!sx'V!sx-V!sx&FO2S4G!sx6GO2S4H!sx&H!sx&g00S=S4Ig00S^S4Jg00TgS4KQ1Vfzg00UnS4Lf|g00W3S4Mg00WPS4NQ2qQ4Np,1S!s0%!#>T&!#78,4O!sA'G!s/&3n!s8'!#C2&{!$fb%S4P!sA6t!sA%Q!sA6z!sA%R!sA5!$:F$S4S!sA68!sA%T!sA6<!sA%U!sA6@!sA%V!sA6D!sA%W!sA6I!sA%X!sA6O!sA%Y!sA6S!sA%Z!sA6W!sA%[Q2rQ4N!$qd@O3O3g00WnS4\!s0$Y6S4]p,1tg00ZE!t%$!#:g&TO3S4^Q!s%-O6S4_g00[YS4`O4S4aO3S4bg00\^S4cg00]gS4dQ!%3n9!s%[dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50Q1ZQ1dQ!uW%!s:%1O1S52O4S53!w`$JQ4cQ50Q1h!sP,!sK%4O1S55O4S56!sP1p!sP-!sK$7O1S58O4S59!sP1v!sP-!sK$:O1S5;O4S5<!sP1}!sP-!sK$=O1S5>O4S5?!sP025!sP-!sK$@O1S5AO4S5B!sP19!sP-!sK$CO1S5DO4S5E!sP1=!sP-!sK$FO1S5GO4S5H!sP1A!sP-!sK$IO1S5JO4S5K!sP1F!sP-!sK$LO1S5MO4S5N!sP1L!sP-!sK$OO1S5PO4S5Q!sP1P!sP-!sK$RO1S5SO4S5T!sP1T!sP-!sK$UO1S5VO4S5!~A%Jg00_0Q52O1S5X!}@$JO1O3S5YO3S5ZO3S5[O3S5\O3S5]O3S5^O3S5_O3S5`O3S5aO3S5bO3S5cO3S5dO3S5eg00`9S5fQ1Vfz!#CH%3nQ3nf=g00aDS5g!#6>%4NQ1L!s2%f0O3i231zpB0123g00abS5hQ1QQ3YO2S5iQ3qQ3TQ1QO2S5j!#Cv&Y!#8P$3TQ3ZO2!#I]'000S5k!#9$&!sY$lg00bJS5mg00bfS5n!t&%f1O3pB0000i242Ha!tN$4S5oQ5lQ5m!t6'!t'/!sF$pg00cJ!#PK$jO2S5qQ!#Sl$3T!s7$!s1%g00d;S5r!sN+!tr3sQ!u[%1HO2S5tQ!uP+1H!uP,r!s\3u!tk&!u;%1H!u;,!u5'v!u51r!u53wQ4NQ2rg00d[S5xO1g00eGS5yQ!s3'gS5zQ4Nf1O2S5{g00fES5|Q4N!sE$fcS5}g00gGS5~!s;'h2S60g00hQS61Q61g00i1S62g00iQS63Q4Ng00j<S64!xj$3O2S65g00j_S66Q65O4g00kFS67O7g00kfQ!t'&Q62O2S68g00lHf0f2g00m:S69Q2og00mTS6:O2S6;Q1L!s9%n4f0f2O2Q6:O3dg00n`!z$$Tf1O3O4S6<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!w$$8S6=!z}+f0f0O3!vx$8S6>f0Q3nO1i297__arith!sg$9i2:7__sat28!s7$:i2;!s7&9!s7$;i2<!s7%30!s7$<i2=!s7&1!s7$=i2>!s7&2!s7$>Q5r!#LS+3gQ1jg00o?S6?!#9y$6@O2S6AO2S6BO2g00o_S6CQ3nQ6Bg010BS6DQ1TQ3p!z'$nQ6BO2S6E!#P1%!s<'!t--!{U%6FO2S6GO2S6HO2g010mS6IQ3pQ6E!s+$Hg011VS6J!sk$pQ69p-0Q3pO2O3g012<S6KQ4N!wZ$q!vc$i2?1x!v|$?!s9%!yE$12aQ3qf1f0O2O1i2@1y!sJ$@!sP%S6L!#3c$Q69!#3P$O2Q6BQ6Gg013?S6M!t3&!s%/3W!t?$!t:&!s19!sJ$Q4N!s~%g013eS6N!td+4HS6OQ3W!tg&4O2i2A1m!sc$Ai2B1n!s1$B!}V$Q!tk&1QO2Q6AQ6FQ!tf9g!tfFg!tf/Q!ta'Q6OQ3g!t\,!tW%!tR'jQ1j!tR'!x+$PQ6@!yB$14lg015QS6Q!tV,6?Q6!tN;6!uC'6?f0O1!t8&?Q1d!t2$PO<OBOBS6RO<O6Q5iQ5kQ5oQ5pQ5qQ5sQ5tQ5uQ5vQ5w!#5Q%!ya%S!#5Q+6F!#5Q'6G!#5Q16T!#5Q/6F!#5Q36U!#5Q/!sh0!sF$VQ4NQ2rQ5xO1Q!#5G%Q5{Q!#53'160S6W!#4%+0Q61!s%$2g016TS6X!sB7Q5}!s=8!#5M%178S6Y!xT$TO2S6Zg017[S6[Q65O4Q67O7S6\!sk@Q65g018BS6]g018iS6^!s<$!s|$1QO2S6_Q1;O3S6`!sy+aO7S6bg019LS6cQ61O1Q6bO8Q68Q6<!#5R$!#5F$!#5=$!vd$8S6d!s{$!#N3%f0O2S6eQ3qf!#UQ$S6f!#\3'3Tf1O2S6g!}^$!#NH%!w9-8S6hf0Q3nfDO!#4d$!#5E$:!#5K$!#5@$!#55$!#5&$i2C!#5;%3!s7$Ci2D!s7&4!s7$DO4O3O6O8Q2XQ5yQ1?O1S6iQ6iQ!#aP%>Q6iO1S6jg019nS6kQ1Vf{Q1RQ1Wg01:oS6lQ4Lf}Q4!}?$2q!#Og0!#OUF|!#OU&6m!sA6!#OU$6!s\7!#OU$6o!sA5!#OU%6p!sA6!#OU$6q!sA6!#OU$6r!sA6!#OU$6s!sA6!#OU$6t!sA6!#OU$6u!sA6!#OU$6v!sA6!#OU$6w!sA6!#OU$6x!#OUJQ4\O3Q4_Q4`O4S6yQ5!z@$zQ1ZO2O1Q1dO4g01<4S6{Q6i!z^%|O3!#=#$g01<VS6}f0O1Q6lQ6yQ52O2O3O2i2E2bs!{K$EO2eQ!#Ur%Q4aQ53O4eQ4IQ4JQ4bQ56Q5dQ!#FE'iQ1dQ4PQ4PfoQ!#F@$4P!u]$LQ4NQ6m!#>B$0123!#5LA6=Q6>f0!v>+p+01B!%=u&1!|/GQ5rQ4PQ6BO2Q6C!s1%Q!#=^%SQ3TQ4PO2S6~Q3q!sN'S70!}g%!s<,GO2S71O2Q6IQ6~Q70!s+$1Q6JQ6~!s%$9p-0Q6~O2O3Q!#=D2!#:,&qQ6L!v6%!#8f%4P!#<p&Q!#8SG6SQ6TQ6UQ6VQ6dQ6h!v92D!|u'72fC!#3GH!#3<$!#314!#3%-6jQ!~t0Q6zQ1h!ys+Q!yd,Q!y_15!y_%!yY96!yY19Q5c!yY,q!yY$QQ4Qfk!yY'Q!yY-n!yYct!yYRQ!yY,Q!yY4QO2S73!x]$!sN%S74!yY%!s<,!yY$5!yY%73Q74!s+$5Q6J!s/$3!yY&73!yYFQ!sx$!yY%Q!yYt!#75$76fB!yY~6zQ1p!yYF8!yY?9!yY1<Q5b!yY,w!yY$RQ4Rfg!yY'R!yY-o!yYcz!yYRR!yY,R!yY4RO2S77!x]$!sN%S78!yY&!s<+!yY$9!yY&7Q78!s+$9!yY$7Q77!yY'7!yYFR!sx$!yY%R!yYt!#=M$7:fA!yY~6zQ1v!yYF;!yY?<!yY1?Q5a!yY,~!yY$SQ4Sfc!yY'S!yY-p!yYb!$|I%!yYMS!yY,S!yY4SO2S7;!x]$!sN%S7<!yY&!s<+!yY$=!yY&;Q7<!s+$=!yY$;Q7;!yY';!yYFS!sx$!yY%S!yYs!#Ce%7>f@!yY~6zQ1}!yYF>!yY??!yY1BQ5`!yY+!$lN$4TQ4Tf_!yY'T!yY-q!yYc8!yYRT!yY,T!yY4TO2S7!#VQ$!sN%S7@!yY&!s<+!yY$A!yY&?Q7@!s+$A!yY$?Q7?!yY'?!yYFT!sx$!yY%T!yYt!#I}$7Bf?!yY~6zQ25!yYFA!yY?B!yY1EQ5_!yY,:!yY$UQ4Uf[!yY'U!yY-r!yYc<!yYRU!yY,U!yY4UO2S7C!x]$!sN%S7D!yY&!s<+!yY$E!yY&CQ7D!s+$E!yY$CQ7C!yY'C!yYFU!sx$!yY%U!yYt!#P=$7Ff>!yY~6zQ29!yYFD!yY?E!yY1HQ5^!yY,>!yY$VQ4VfW!yY'V!yY-s!yYc@!yYRV!yY,V!yY4VO2S7G!x]$!sN%S7H!yY&!s<+!yY$I!yY&GQ7H!s+$I!yY$GQ7G!yY'G!yYFV!sx$!yY%V!yYt!#VU$7Jf=!yY~6zQ2=!yYFG!yY?H!yY1KQ5]!yY,B!yY$WQ4WfS!yY'W!yY-t!yYcD!yYRW!yY,W!yY4WO2S7K!x]$!sN%S7L!yY&!s<+!yY$M!yY&KQ7L!s+$M!yY$KQ7K!yY'K!yYFW!sx$!yY%W!yYt!#\m$7Nf<!yY~6zQ2A!yYFJ!yY?K!yY1NQ5\!yY,G!yY$XQ4XfO!yY'X!yY-u!yYcI!yYRX!yY,X!yY4XO2S7O!x]$!sN%S7P!yY&!s<+!yY$Q!yY&OQ7P!s+$Q!yY$OQ7O!yY'O!yYFX!sx$!yY%X!yYt!#c,$7Rf;!yY~6zQ2F!yYFM!yY?N!yY1QQ5[!yY,M!yY$YQ4YfK!yY'Y!yY-v!yYcO!yYRY!yY,Y!yY4YO2S7S!x]$!sN%S7T!yY&!s<+!yY$U!yY&SQ7!sB$7U!yY$SQ7S!yY'S!yYFY!sx$!yY%Y!yYt!#iE$7Vf:!yY~6zQ2L!yYFP!yY?Q!yY1TQ5Z!yY,Q!yY$ZQ4ZfG!yY'Z!yY-w!yYcS!yYRZ!yY,Z!yY4ZO2S7W!x]$!sN%S7X!yY&!s<+!yY$Y!yY&WQ7X!s+$Y!yY$WQ7W!yY'W!yYFZ!sx$!yY%Z!yYt!#o]$7Zf9!yY~6zQ2P!yYFS!yY?T!yY1WQ5Y!yY,U!yY$[Q4[fF!yY'[!yY-x!yYcW!yYR[!yY,[!yY4[O2S7[!x]$!sN%S7\!yY&!s<+!yY$]!yY&[Q7\!s+$]!yY$[Q7[!yY'[!yYF[!sx$!yY%[!yYt!#uu$7^f8!yY~6zQ2T!yYFV!yY?W!yY1!$>4'g01=S!$Yv$?O2Q!$_%$1Rg01>^Q6l!sb$!uZ$_g01?<Q1!&Uw&!t_%RQ7_O1O3!t;1XO4eg01?Z!t=%O2O6!s$=g01@;S7`!se+2qQ4JQ53Q5eO3S7aO4eQ!sE+Lf|!#~9]{Q3tO2O2!s>6w!s>:z!s>:}!s>941!s>:4!s>:7!s>::!s>:=!s>:@!s>:C!s>:F!s>%!#}mUQ7aO4g01AC!xM$!xf${Q6yO!$Jt&5X!s/'!$EF%Q!$Ey'!$FT'!$G/'!$Gb'!$H='!$Hp'!$IK'!$I~'!$JY'!$K4'!$Kg'53!$FG+!s$=S7bf0O4!yf&{Q6yQ7b!yw,{!$,2d!yw9|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!ywab!yw$BRS7c!#4A&Mf~Q2^O2S7dQ1SO3Q5mfxQ1O!$uX%!sK$7dQ1RQ!$2@$~!x4^}!$$I%!s>6t!s>:!x48}!#mP%!s>68!s>:<!s>:@!s>:D!s>:I!s>:O!s>:S!s>:W!x4\S7eQ50O2O1!ws$O2S7feQ7feg01BmS7gQ7ef~Q2qg01D6S7h!$1w$DVS7iO2S7jg01E_S7kQ4NQ7iQ1QQ50O4Q2rQ7jO1O3S7lO3eQ7g!x]e!}k9}!}k:}!}k:}!}k:}!}k:}!}k:}!}k:}!}k:}!}k:}!}k:}!}k:}!}k_f~Q7lO3Q7cQ1TQ3UQ3q!$}97!s%~!s%c2EO1S7m!$v737n!s93!s$qS7oO1S7pO2S7q!#G3$!#GW+OO2S7rQ3qQ4OQ!sJ%sO2S7t!sM01GO2S7uQ3qQ1G!sM&vO2S7w!sM'!$O8&!wV%7!&mf$7xO2S7yO2S7z!sv1!y&'~!$7+'{O2S7|Q3qQ7{Q!s_%}O2S7~!s_<!$12$80O2S81Q3qQ80!s_%8!s>$3!s_<!$'8$84O2S85!s_$4!s_&6O2S87!s_;!#}>%88O2S89!s_$8!s_&:O2S8;!s_<!#wD$8<O2S8=!s_$<!s_&>O2S8?!s_<!#qJ$8@O2S8A!s_$@!s_&BO2S8C!s_<!#kP$8DO2S8E!s_$D!s_&FO2S8G!s_<!#eV$8HO2S8I!s_$H!s_&JO2S8K!s_<!#_\$8LO2S8M!s_$L!s_&NO2S8O!s_<!#Yb$8PO2S8Q!s_$P!s_&RO2S8S!s_<!#Sh$8TO2S8U!s_$T!s_&VO2S8W!s_<!#Mn$8XO2S8Y!s_$X!s_&ZO2S8[!#9F$8\O2S8]O2S8^O2S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2Q7cQ3UQ7q!#Ot@p-0Q!$PM?Q!$PH8Q!$PC96\g01F?S8j!sE7f3O6S8kO7Q!$Ny'\!$NyBi2F4__p!$]>$FS8l!u%&1TQ6ef1O2Q6g!$N\-!s+$FS8mf0Q!%83'!%5h6!s+%!#5Z3S8nO2!%/'$8op,1SfKO3!#RcF!w/~!w/68k!$TOBFcS8pQ4NQ65!$SZ%8n!#VX$[Q!$Sp%_Q10Q3XO1O3S8q!$Sj&8r!wg-!$ToAQ6]!t'&7pO2S8s!sk&!xDC!x<%!x9+f1!wr%f0Q!wE+O2!$T/$7pO2!xO5f0Q3U!weOO4Q7cQ7tQ8i!s/$rQ7s!wyD!to&!#B_$5xg01GFS8tg01H2S8u!w/%H[S8v!u>$^O2Q!s<$Q!s7&\Q1]O1O2!s6']O2O3S8wO3g01IDS8x!#?}$5x!#D}$!$h}&1J0S8yQ4NQ!$i'$2O2S8zf!s@$NS8{!#@V$4!yRZ!xBA!$Zs$dO2!y?$!$iP$!#Xl%2S8|!xO&Q!~@:4O6!~=/!#3CQ!s|;5O6S8}!zULZQ6[Q!{c+8|O3S8~!zX+!#3xDG4__x!#\`$G!zh%i2H4__p!s:%H!y00!#88%df1O2f2!$QL%gf4!$pB&Q1Wf2f3O2S90O!$a4/!{6-G!{<%!s+$Hf0Q8oQ3l!%'7'!{N$GfKO6!{PG!{<N!{?'Q8t!zw1`!{0'g01Jl!s-%KU!y0$`!{5,_O2O3Q8wO3O3Q!{29Q!{,%8zf!s1'!{8%3O2f3Q!{0+!{2\8}!{LX!y3%8|g01L>Q!{],`O2!{Z'4O2S91!uQ$6[!sF'iO2!{g'!|k]!%'d%!|p%91!|`B6O6O7O7!|d`!#7xK8~Q6]Q!#7m,!#7oGGi2I4__x!#kV$I!#8'%!|95!#8:$!%K6$SQ1Wf1Q3gQ3`f!#VM$!%Bh4f2O2f4O!sE%!|f$!s_+!#8v0Q90!#8w0!|m7I!|s23kQ3f!%Ce+!||47!||G!#9N%wQ8h!s/$uQ7v!#>I~!#>I4!z0GK!#7u%!$kb&Q8kO7S92!#6OMg01LaQ!#?6-1FO2S93O3S94!#>6X!x<$Kf0O!'#L$95!#61&@f1!t,&6!#><:cp,2sp!%KV$O3S9!wtH!#C'~!#C'S!vh$[Q!#BX'O7S98!wXI94!}^2!#BMTf0!|M&S99!|P$6!#BI=b!w32:!w3G!|%&zQ8gQ7cQ3pQ7y!#tKA8lQ!#I0$sQ3nfE!#HH~!#HH]6a!#GHWx!#93'!wvIS9;!wy/6f!#G9'x!wn7S9<f0Q3p!vXN!wh&~Q8f!s/$|Q7}!whKq!#R9'p+01EQ1kO2S9=O2S9>Q3rO2Q9>fD!x0gQ9;Q!uR%!~{$9>!t&P!uZ%83Q8e!s/$1Q82!uZ\tO2S9?O2S9@!uZ&@fC!uZw@!t&P!uZ&7Q8d!s/$5Q86!uZ\zO2S9AO2S9!%LZ$Q9BfB!uZwB!t&P!uZ&;Q8c!s/$9Q8:!uZ[22O2S9CO2S9D!uZ&DfA!uZwD!t&P!uZ&?Q8b!s/$=Q8>!uZ\8O2S9EO2S9F!uZ&Ff@!uZwF!t&P!uZ&CQ8a!s/$AQ8B!uZ\<O2S9GO2S9!%RR$Q9Hf?!uZwH!t&P!uZ&GQ8`!s/$EQ8F!uZ\@O2S9IO2S9J!uZ&Jf>!uZwJ!t&P!uZ&KQ8_!s/$IQ8J!uZ\DO2S9KO2S9L!uZ&Lf=!uZwL!t&P!uZ&OQ8^!s/$MQ8N!uZ\!x1$MO2S9N!uZ&Nf<!uZwN!t&P!uZ&SQ8]!s/$QQ8R!uZ\OO2S9!s'$P!uZ&Pf;!uZwP!t&P!uZ&WQ8\!s/$UQ8V!uZ\SO2S9QO2S9R!uZ&Rf:!uZwR!t&P!uZ&[Q5m!s/$YQ8Z!uZ\WO2S9!u_$!%MD$Q9Tf9!uZwT!t&PO4Q1OO4!s$A!#q5-g01MDS9UQ4Lp+01@!$&,T7{!s/&80!s/'4!s/'8!s/'<!s/'@!s/'D!s/'H!s/'L!s/'!%d<&8!%c1&8X!$,`X9VQ4|O2S9W!#XR%WQ7p!#Xy&!#t/'9UQ9VQ4}O2S9X!sO&X!sO>~O2S9!%VF%9Y!sO=51O2S9Z!sO&Z!#LM$!sO84O2S9[!sO&[!sO>7O2S9\!sO&\!sO>:O2S9]!sO&]!sO>=O2S9^!sO&^!sO>@O2S9_!sO&_!sO>CO2S9`!sO&`!sO>FO2S9a!sO&a!sO>IO2S9b!sO&b!sO>LO2S9c!sO&c!sO>OO2S9d!sO&d!sO>RO2S9e!sO&e!sO>UO2S9!#Q6$Q9f!sO'5mO2!s$AS9geQ9geg01NIS9hQ9VQ2qQ7hQ6QQ4NO2S9iQ7k!s4%Q4|Q7pO4S9jQ2qQ!s@0}!s@&k!s@4~!s@&l!s@351Q7xO4S9m!s@44!s@&n!s@47!s@&o!s@4:!s@&p!s@4=!s@&q!s@4@!s@&r!s@4C!s@&s!s@4F!s@&t!s@4I!s@&u!s@4L!s@&v!s@4O!s@&w!s@4R!s@&x!s@4U!s@&yQ2rQ9iO1S9z!#4HBS9{O2eQ9h!#6h\!$%`,!$9o8~!$9o9~!$9o9~!$9o9~!$9o9~!$9o9~!$9o9~!$9o9~!$9o9~!$9o9~!$9o9~!$D\_9{!$+4$4!%Qn+Q!%s,$Q!%rp0Q1]f0O8S9!&%W%9|Q1AQ7nO1S9!v^$S9~pB112?Q1T!suG!#{<$!sz$:!&%Y%:0Q!sr&:1!sr%S:2!suJ^!sp%!&%Q%:3Q3j!sp%4!sp'5!spJ_!sp%!&%I%:6!u^$mO1S:!xN$S:8!sx'9!sxJ`!sx%:!sx&:!u\+;!sp'<!spJa!sp%=!sp&=Q1AQ19O1S:>O!%V?$!su$!wJKb!su%@!su&@!tg+A!sp'B!$34$:CO2S:DO2S:EO2S:FO2S:GO2!#xB$OSS:HQ4^f0O2S:IQ9~epB012?Q7cQ:2Q:GQ4NQ:IQ:1!s?/5Q:F!sg%Pl!sd&Q:4!sH/9Q:E!sH%R4!sH+8!sH/<Q:D!t'';!s?/?Q:C!sa%SMp!&C=$!uv3f0O8!sX-BQ5m!sq$Hg01Tj!#rE$!tA%A!t$'!#E-2!w-2g01V>S:J!#55%B!#55\p+01A!$M`8!sA&t!sA=z!sA<!$Mi7!sA&8!sA=<!sA=@!sA=D!sA=I!sA=O!sA=S!sA=!$N%]:K!#52$3S:L!{o&L!{o&!#5#8:JQ:K!#4o,3S:M!s_&M!s_G^!sZ%N!sZ&N!#4Y%!sZ@_!sZ%O!sZ&OQ!#4;$!sZ@`!sZ%P!sZ&P!tjGa!sZ%Q!sZ&QQ!#3_-!sZ:b!sZ%R!sZ&R!t61!#D,2S:SeQ:Seg01WDS:T!|:&A!|:a@!|:=@!|:=@!|:=@!|:=@!|:=@!|:=@!|:=@!|:=@!|:=@!|:=@!|:=@!|:_Q!#D311]Q9}!s=6!|%%!sB9^Q3j!s=6_Q:7!s=6`!sk9aQ:>!s=6b!sT%!#E_2S:UO2eQ!z&m3!yg=!#ES7!sA&!z&=!#EY7!sA%!#E\7!sA&4!sA=7!sA=:!sA==!sA=!z{=!#En7!sA&!#Eq]:UO2Q7cg01XNQ1V!sw%:KQ7kg01YWS:VQ2og01Z^!&10&FO3S:WQ2tO4S:XO4S:Y!#]~%!#4^$2UO!&Y'&1G!$+h$:Z!#]P$!#\}?!#~[[!$/aO!$8}%94!#~H%2TO2O3!$'BV!$/H+WQ96!so%!#~I5Q!$/4~!$/4C!$-CJ!v4+9!~$$[Q6[Q!%wQ'!v5Q9!xk&96!xk$!&1X2!v5+:!v5G!#D'$!w-+6lQ:K!%q$$:\!w9&!t=&:\!t=,O2eg01[eS:]Q:KQ:WO2eQ2op-0g01\kQ!{;$Q:XO3g01]H!{^-g01^M!sF-S:^O4Q!sm&^O2n010!s#$20101eQ:YeQ1OO4g01^jS:_!|Q/!#YS$!sr$O2S:`Q:XQ2rQ:`O1O3S:aO4eQ!sX-!#FLi!#64;A!#64<A!#64<A!#64<A!#64<A!#64<A!#64<A!#64<A!#64<A!#64<A!#64<A!#64`!$yV$`4p,2fxQ1Vg01aAS:bQ4pg01b\S:cQ2qQ1>Q7iO1Q6{Q7iQ5!tY&!s<25!s<88!s<8;!s<8>!s<8A!s<8D!s<8G!s<8J!s<8M!s<8P!s<8S!s<8V!w>%!s<&!wC?S:dQ7lQ9{Q:ap+01CQ!|#ZB!|#=B!|#=B!|#=B!|#=B!|#=B!|#=B!|#=B!|#=B!|#=B!|#=B!|#=B!|#RS:eQ4\!|$%Q2[Q2\!|m%2]g01cdQ5!t3$7iQ4d!#F-$!s4%!s='g01dnQ50g01f7Q1FO1O!sW/_!sW+4dQ1`!s40a!s40b!s40c!t7,5!s/'8!sF,4f!sT/4g!s40h!s40i!s40j!s40k!s40l!s40m!tP,;!s/'>!s/'A!s/'D!s/'G!s/'J!s/'M!s/'P!s/'S!s/'V!t6-x!tD0y!s40z!s40{O1Q2r!}%%3!s$aS:fQ2rg01g@S:gO1Q1\Q5U!t<%9iQ!#mK'!#m:'!#m%'!#lp'!#l_'!#lN'!#l='!#l+'!#ks'!#kb'!#kQ'!#k@'!#k/'!#jv'!#je'9y!s/&!#Ma-7x!#Ma<!sB8^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=84e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=%!#rqD!s$cQ2qQ:VQ:WQ2rQ:VO1O3Q2r!#F]%:VO2!#3a$:V!#3w%h!s%'i!#yP$:hQ6QO2S:iQ7iO2S:jQ7kQ!s4$!s/$hQ6QQ7k!sV%!#Pw$O4!%D;$5V!uo%!sYEP!sY+S!sYKL!sY+P!sYKF!sY+M!sYKA!sY+J!sYK=!sY+G!sYK9!sY+D!sYK5!sY+A!sYJ1}!sY+>!sYKv!sY+;!sYKp!sY+8!sYKh!sY+5!sYKZ!sY+2O4!z~$j!#;a?9S:kQ7bQ69Q7hg01hGS:lQ5y!%Br$2S:m!t7$!s9+Q!sU$O4S:nO2Q1LQ:mg01iQQ1VQ:bQ4pQ6:Q:cQ:dg01jSQ2[!#Fj$g01k`Q4NQ:eO2Q:aO5Q!%D#&8Q:nO3dQ6;g01l@S:oQ16f0O1Q16f1O1Q1!%>h$6f2O1f1f0!%M`'1ef3!$o:$ef3!'+i$S:p!#TG$!sI,2f1!sI%2f0O2!sc%16f3O1!sA$!',D%S:qQ:p!sB&4O1!t$$!sB&g01l^f2!tJ%f0n20!#S9&12!s-%0i2J2b!$q6$Ji2K2b!$~P$K!s+$BQ!uJ4:qpB112J!s+$K!s+$Bf0Q1;Q2\Q1RQ2[O1S:r!%Rc%2[!w3%!#FV'2\!uI$Q1;Q:rO2O3dO4i2L1HpB212Lf4f3!t~&L!'4Q-g01mBS:s!#TG%D!#TG`C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#KF<C!#TG^S:tg01nHQ:kO1S:u!{f%TQ2nQ1LQ2oQ!+kU$1oMg020VQ7lg021_O2Q:u!tC%tO3S:vQ!'6#,p+01!+;$5!y8$22cS:w!#Za%BQ:tQ:kO4!':{0!yS%!#M,$!+@&2!%IC%:tg023h!u+&xO2O1g024kS:yQ:t!s_$g0263!sG&zO3!';[%O2O!'7?,!'<O/!zw+E!$A_U!w_'76!s/':!s/'>!s/'B!s/'F!s/'J!s/'!t;&Q7!&~6&7!&}'&7!&{x&7^!xOZ{Q!xE0!wr5G!wr8Q!wm+CQ:{!wm:E!wm&C!wm:{Q!wc%Q:yQ:{!ss&!wT9!'@{<!yf$!t7&D!'A%6!s?,!u\&!'A+2!ty%!'A/59=!s70cQ9?!s70dQ9A!s70eQ9C!s70fQ9E!s70gQ9G!s70hQ9I!s70iQ9!+930jQ9!'xb0kQ9!'ci0lQ9!'RH0mQ9S!'@36p+01H!'Jt^!{q1G!#7j`F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!#{E<F!$+Y`|!~ACI!~ABEQ:|!~A:G!}0&E!~A:|!~A/|!ss&!~A3!yk0H!ykaG!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yka}Q:uf1!yk51M!#G5$!t4&J!yqBFQ:}!yq:H!yq&!+I]11!yq'}!yq/}!ss&!yq1!#9+@J!t/&H!#9+:H!#9+BI!'S58!sA&kO2S:!+f#0c!sD,tO2S;!+f&0d!sD,zO2S;!+f,0e!sD+22O2S;!tF1f!sD,8O2S;3!#9m1!sD+<O2S;!+f60h!sD,@O2S;5!#:/1!sD+DO2S;6!#:<1!sD+IO2S;7!#:I1!sD+OO2S;8!#:V1!sD+SO2S;9!#:c1!sD+WO2S;:!#:p:L!#:p]!#3}'J!#3}Z:~!|m2;0!s731!s73!}H3;3!s734!s735!s736!s737!s738!s739!s73:!~]ZQ:uf3!~Z86!~Z-M!~ZBI!wA&K!#8@`J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@_;;!#7N9K!#6E%I!#6E04!#7N%;;!#7N,;;!sP%!#7N2!y_57!y_-N!y_B!$KA&L!y_aK!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_a<!y_:L!y_&!+T:15!y_'<!y_/<!sP%!y_0!#>,@N!t,&L!#>,:L!#>,BM!#>,<M!'j?8!sA&t!sA2d!sA,z!sA2!#=|&M!'jH8!sA&!'jK6!sA&!'jN6!sA&@!sA2i!sA,!'jT6!sA&!'jW6!sA&!'jZ6!sA&!'j]6!sA&!'j`9p+01Pf1O2S;=!#=dY!#3J19f1O2Q!st3!#3A/M!#3A%O!#3A`N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A`>!#3A9O!~:&M!~:18!#3A&>!#3A->!sP%!#3A0!y'/N!y'&P!y'aO!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'a?!y':P!y'&!+Z|19!y''?!y'/?!sP%!y'-!#9D@R!t'&P!#9D:P!#9DBQ!#9D<Q!#PK$;@!#9G7Q!#PK%A!#9J7Q!#PK%B!#9M7Q!#PK%C!#9P7Q!#PK%D!#9S7Q!#PK%E!#9V7!+Vz$S;F!#9Y7!+Vs$S;G!#9\7!+Vl$S;H!#9_7!+Ve$S;I!#9b7!+V^$S;J!#9e7!+VZ$S;K!#9h:T!#PK^!#37&P!#37%R!#37Z;@!|#2;A!s73B!s73C!s73D!s73E!s73F!s73G!s73H!s73I!s73J!s73K!}oZ!}l:S!|g&Q!|g1<!&<W'!sK%!#7@_R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@`L!#6`-!x#$Q!#6`0!xk3T!xk&!+`Y$S;M!xn+=Q1RQ3nO1S;N!sH,O3S;O!&T0'!su%!s[3!yK+T!yKaS!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yKaP!'MY$!yK%P!xZ&rQ:g!$;,$!yP:U!yP&S!yP&Q!xs+>Q!yH%!s@%!#89&ef0O1Q;OQ!+2b$;NQ1<!s|5V!s|&T!s|&R!s|+?f0!s?,O!%qU$2!#>=%g0277S;!&X4$O1O6!zX'!tc-!#>f'!te'g028>!#?W=W!tY&U!#?W:U!#?WBV!#?W<V!#?W%T!#?W7V!#?W%U!#?W7V!#?W%V!#?W7V!#?W%W!#?W7V!#?W%X!#?W7V!#?W%Y!#?W7V!#?W%Z!#?W7V!#?W%[!#?W7V!#?W%\!#?W7V!#?W%]!#?W7V!#?W%^!#?W7V!#?W%_!#?W:Y!#?WXf?Q7c!y^'!zE-!xm+T!xm-!tA%!,SS$^O2S;`!,z~/;a!u/-x!tf&U!y4&S;b!sD-y!sD,!y7$cO3S;d!sG-z!sG,!y:$eO3S;f!sG-{!sG,!y=$gO3S;h!sG-|!sG+!y@%iO3S;j!sG-}!sG,!yC$kO3S;l!sG-~!sG,!yF$mO3S;n!sG,30!sG,!yI$oO3S;p!sG-1!sG,!yL$qO3S;r!sG-2!sG,!yO$sO3S;t!sG-3!sG,!yR$uO3S;v!sG-4!sG,!yU$wO3S;x!sG-5!sG,!yX$yO3S;z!y[01MfA!#dF,X!ya5S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2f0Q7cQ;aQ<9g028XS<:Q1<Q!y]$!#<>+V!#Fl[cO2S<;!s:1eO2S<<!s:1gO2S<=!s:1iO2S<>!s:1kO2S<?!s:1mO2S<@!s:1oO2S<A!s:1qO2S<B!s:1sO2S<C!s:1uO2S<D!s:1wO2S<E!s:1yO2S<F!#;BX<Gg0296S<HQ:f!}q$!&ik&:ZO1S<If;Q2^O1Q69Q1<Q<IO2O6!y2&;`Q<IO3Q5g!sA%!yF$LQ1<f0!~[/!#:G$g02:;!u'$<Q1R!t/%!+JB$!'qr%<!yk%Q1R!$xvBQ!$u_@!$u=?:[Q!'||%!&1o%!$u,>!tf$!$Dv$WQ1@f0!$sg$1FO2f!'{\'f0!u`&!$t|G8Q!,\k$^!si$6i2M1A!sA$M!{f$bQ<8Q!{a%2x!{a&<GQ!wd%1f!wd&;N!,v+$!w\';N!w\-2xQ;NO3!#?L/!~&,!sk$S<J!&v/'!#?$&Q!#>{-!sV+@!sV$!s?%!xW&!sT%!xY/!~x%!#7s&<!$I<$2!tO&!sD%!+wO$S<!s~$<Ki2N2r!+,e$N!yp'L!t6&p+01SO6Q!tr$!wU%M!v@-dQ<7!v@'y!v@4k!z~,<;O1S<!,y6%!z~+M!vH/yQ<M!vH+1R!|^'!&t7%!vU1!~O$N!vU/Q;TQ;SQ;T!vQ4kO2Q;T!|$+!uy+!sj$O!vZ8k!#6U$!vW$!ty&OO2Q!t@$!u{5fQ<6!u{'z!u{4t!u{-<O1S<P!,{p$!u{+P!u{/zQ<P!u{6U!u{7tO2S<Q!u{1U!u{$U!u{4tO2Q;U!u{5!sj$R!u{8t!u{5RO2Q!t@$!u{5hQ<5!u{'{!u{4z!u{-=O1S<S!,~U$!u{+S!u{/{Q<S!u{6V!u{13@!uq1V!uq$V!uq-36Q;V!uj5zO2S<T!uj8z!uj5TO2!t9%!uj5jQ<4!uj'|!uj3!#OB$!uj&>O1S<Uf;Q22!uj,U!uj/|Q<U!uj6W!uj2A!uj1W!uj$W!uj/7Q;W!uj422O2S<V!uj7!#sm$!uj1VO2!t9%!uj5lQ<3!uj'}!uj48!uj-?O1S<Wf;Q28!uj,W!uj/}Q<W!uj6X!uj2B!uj1X!uj$X!uj/8Q;X!uj58O2S<X!uj88!uj5XO2!t9%!uj5nQ<2!uj'~!uj4<!uj-@O1S<Yf;Q2<!uj,Y!uj/~Q<Y!uj6Y!uj2C!uj1Y!uj$Y!uj/9Q;Y!uj5<O2S<Z!uj8<!uj5ZO2!t9%!uj5pQ<1!uj&30!uj4@!uj-AO1S<[f;Q2@!uj,[!uj-30Q<[!uj6Z!uj2D!uj1Z!uj$Z!uj/:Q;Z!uj5@O2S<\!uj8@!uj5\O2!t9%!uj5rQ<0!uj'1!uj4D!uj-BO1S<]f;Q2D!uj,]!uj/1Q<]!uj6[!uj2E!uj1[!uj$[!uj/!s[$!uj4DO2S<^!uj8D!uj5^O2!t9%!uj5tQ;~!uj'2!uj4I!uj-CO1S<_f;Q2I!uj,_!uj/2Q<_!uj6\!uj2F!uj1\!uj$\!uj/<Q;\!uj5IO2S<`!uj8I!uj5`O2!t9%!uj5vQ;}!uj'3!uj4O!uj-DO1S<af;Q2O!uj,a!uj/3Q<a!uj6]!uj2G!uj1]!uj$]!uj/=Q;]!uj5OO2S<b!uj8O!uj5bO2!t9%!uj5xQ;|!uj'4!uj4S!uj-EO1S<cf;Q2S!uj,c!uj/4Q<c!uj6^!uj2H!uj1^!uj$^!uj/>Q;^!uj5SO2S<d!uj8S!uj5dO2!t9%!uj5zQ;{!uj'5!uj4W!uj-FO1S<ef;Q2W!uj,e!uj/5Q<e!uj6_!uj2I!uj1_!uj$_!uj/?Q;_!uj5WO2S<f!uj8W!uj5fO2!t9%!uj12nQ2uf9f1g02:Xf1Q2sQ2sQ6;f0O5O2i2O2Hr!sp$O!s+$0O4!s$Ai2P3Hms!t,$Pi2Q4__rc!s4$Q!sg$Pi2R4Hinv!s4$R!+C[$n211100001012!s/$0!#kg$Li2S3Hf!tP%S!sSET2H!-Pk$T!sRC!s+$1!sL'0!sL-12?000i2U1e!u-$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!us%Yi2Z4Hsc!+L\$Zi2[3Hs!v$%[i2\3U2!%J4$\i2]3U!#Qn%]i2^3U!#R%%^i2_3U2!+>U$_i2`3U2!&&w$`i2a3U2!'Bm$ai2b3U2!#Qu$bi2c3U2!tC%ci2d3U1!#R1$di2e3U1!+N]$ei2f2U!s?%fi2g2U!s>%gi2h2U!sq%hi2i2C!s2%ii2j4Htt'!s4$ji2k5Hre!s5&ki2l4Hsp!s4%li2m2_H!v~$mi2n3HS'!s3$n!w37!wY%i2o3HL!sf%oi2p3C!#Tp%pi2q3C26!s3$q!xnEr3C25!s3$r!sSEs3C24!s3$s!sSEt3C2!|a%t!sSEu3C2!#e[$u!sSEv3C2!$v=$v!sSEw3C2!s3%w!sSEx3C19!s3$x!sSEy3C1!%O-$y!sSEz2C!t#%z!sRE{2C!s~%{!}JHi!sL=i2|2P!vv%|i2}2P!vU%}i2~2M!&c%$~i302H!s2$3!s|%Ai315regs!s5$31i324regs!s4$2o").
Qed.

Goal True. idtac "epi_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem build_tree_run : forall regs,
  GenBitlenModel.bt_safe ds t ->
  getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off t) -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_build_tree) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (build_tree ds t)
    /\ trees_rod_clear6u m'
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs HSAFE P10 P11 P2 P1.
  pose proof elems_range as He. pose proof tsize_elems as Hte. pose proof Htt as Htt'. pose proof (BuildTree6u_6.ml_range t) as Hml.
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & HTL & _).
  pose proof (tree_lens_fc ds t HTL) as LFC0. pose proof (tree_lens_dl ds t HTL) as LDL0.
  pose proof HTL as (_ & _ & _ & _ & _ & _ & LBC0 & LHP0 & LDP0).
  (* [comment removed for export] *)
  unfold GenBitlenModel.bt_safe in HSAFE. cbv zeta in HSAFE.
  destruct HSAFE as (RFC0 & ROL0 & RSL0 & HS1).
  assert (E0 : set_heap_max (set_heap_len ds 0) HEAP_SIZE = X0).
  { unfold BuildTree6u_1.X0. rewrite <- (bt_upd_self ds t) at 1. rewrite bt_set_heap_len, bt_set_heap_max. reflexivity. }
  rewrite E0 in HS1. unfold BuildTree6u_1.X0 in HS1.
  (* [comment removed for export] *)
  destruct (BuildTree6u_1.pro_blk _ _ _ _ _ _ _ _ _ t HH regs P10 P11 P2 P1) as (R0 & m1 & Hms0 & HC0 & HR0 & HFRM & HLOC & Hfr0).
  (* [comment removed for export] *)
  destruct (BuildTree6u_1.l1_loop _ _ _ _ _ _ _ _ _ _ HH (tree_fc ds t) (ds_bl_count ds) 573 (ds_opt_len ds) (ds_static_len ds) (max_code ds t) RFC0
              (Z.to_nat E) 0 R0 m1 m1 (tree_dl ds t) (ds_heap ds) 0 (ds_depth ds) (-1)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; split; reflexivity) LDL0 LHP0 LDP0 HC0 HLOC HR0)
    as (R1 & m2 & DL1 & HP1 & HL1 & DP1 & mc1 & E1 & Hms1 & HC1 & HR1 & Hhl1 & LDL1 & LHP1 & LDP1 & Hinv1 & Hfr1).
  unfold BuildTree6u_1.L1 in E1. rewrite Z.sub_0_r in E1.
  rewrite E1 in HS1. cbv beta iota in HS1.
  (* [comment removed for export] *)
  destruct (BuildTree6u_2c.c_phase _ _ _ _ _ _ _ _ _ _ HH R1 m1 m2 DL1 HP1 HL1 DP1 mc1 HC1 HLOC Hhl1 Hinv1 RFC0 LFC0 LHP1 LDP1 ROL0 RSL0 HR1)
    as (R2 & m3 & FC2 & HP2 & HL2 & DP2 & OL2 & SL2 & mc2 & E2 & Hms2 & HC2 & HR2 & Hhl2 & Hmc2 & LFC2 & LHP2 & LDP2 & ROL2 & RSL2 & Hfr2).
  unfold BuildTree6u_2.L2 in E2. rewrite E2 in HS1. cbv beta iota zeta in HS1.
  rewrite (bt_set_max_code ds t) in HS1. rewrite !(bt_heap_len ds t) in HS1.
  destruct HS1 as (Hheap3 & Hdepth3 & Hfreq3 & HS4).
  assert (PQ2 : BuildTree6u_pq.PQ t HL2 HP2).
  { intros i Hi. pose proof (Hheap3 i Hi) as X. rewrite bt_heap_get in X. exact X. }
  assert (RDP2 : forall i, 0 <= i < 573 -> 0 <= arr_get DP2 i < 256).
  { intros i Hi. pose proof (Hdepth3 i Hi) as X. rewrite bt_depth_get in X. exact X. }
  assert (RFC2 : forall i, 0 <= i < tsize t -> 0 <= arr_get FC2 i < 65536).
  { intros i Hi. pose proof (Hfreq3 i Hi) as X. rewrite bt_Freq in X. exact X. }
  (* [comment removed for export] *)
  assert (Hhl2' : 2 <= HL2 <= 572) by lia. assert (Hmc2' : 0 <= mc2 < 600) by lia.
  destruct (BuildTree6u_3.d_pro _ _ _ _ _ _ _ _ _ _ HH FC2 DL1 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2 RFC2 Hhl2' LFC2 Hmc2'
              R2 m1 m3 HP2 (max_code ds t) regs HC2 HLOC HFRM PQ2 LHP2 HR2)
    as (R3 & m4 & Hms3 & HD3 & HLOC4 & HFRM4 & C8_4 & HO3 & Hfr3).
  assert (Hdiv : 1 <= HL2 / 2 /\ HL2 / 2 * 2 <= HL2) by (pose proof (Z.div_mod HL2 2 ltac:(lia)); pose proof (Z.mod_pos_bound HL2 2 ltac:(lia)); lia).
  destruct (BuildTree6u_3.d_loop _ _ _ _ _ _ _ _ _ _ HH FC2 DL1 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2 RFC2 RDP2 Hhl2' LFC2 LDP2
              (Z.to_nat (HL2 / 2)) (HL2 / 2) R3 m4 m4 HP2 ltac:(lia) HD3 HO3 ltac:(lia) ltac:(lia))
    as (R4 & m5 & HP4 & E4 & Hms4 & HD4 & HO4 & Hfr4).
  unfold BuildTree6u_3.L3 in E4. rewrite E4 in HS4.
  (* [comment removed for export] *)
  destruct HD4 as (HC4 & PQ4 & LHP4).
  destruct (BuildTree6u_4.e0_blk _ _ _ _ _ _ _ _ _ _ HH (ds_bl_count ds) OL2 SL2 mc2 R4 m4 m5 FC2 DL1 HP4 HL2 573 DP2 regs
              HC4 HLOC4 C8_4 HFRM4 (conj PQ4 LHP4) (conj RFC2 (conj RDP2 (conj LFC2 LDP2))) LDL1 Hhl2' HO4)
    as (R5 & m6 & Hms5 & HE5 & HLOC6 & HFRM6 & HR5 & Hfr5).
  destruct (BuildTree6u_5.e_loop _ _ _ _ _ _ _ _ _ _ HH (ds_bl_count ds) OL2 SL2 mc2 573%nat R5 m6 m6 FC2 DL1 HP4 HL2 573 DP2 E
              HE5 HLOC6 HR5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6 & m7 & FC5 & DL5 & HP5 & K & DP5 & E5 & Hms6 & HE6 & HF6 & HK & Hfr6).
  rewrite E5 in HS4.
  rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t) in HS4. unfold SMALLEST in HS4.
  rewrite !(bt_heap_get ds t), !(bt_heap_set ds t) in HS4.
  destruct HE6 as (HC6 & (PQ6 & LHP6) & (RFC6 & RDP6 & LFC6 & LDP6) & LDL6).
  assert (Rh1 : 0 <= arr_get HP5 1 < tsize t) by (apply PQ6; lia).
  rewrite !(bt_heap_max ds t) in HS4.
  destruct HS4 as (PQH & RDL5 & HSg).
  rewrite !(bt_tree_dl ds t) in RDL5.
  rewrite !(bt_bl_count ds t), !(bt_set_bl_count ds t) in HSg. change (MAX_BITS + 1) with 16 in HSg.
  rewrite !(bt_heap_max ds t), !(bt_heap_get ds t) in HSg.
  rewrite (arr_get_set HP5 (K - 1) (K - 1)) in HSg. unfold arr_inb in HSg. rewrite LHP6 in HSg.
  replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true in HSg
    by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia).
  rewrite !(bt_set_Len ds t) in HSg. rewrite !(bt_heap_max ds t) in HSg. replace (K - 1 + 1) with K in HSg by lia.
  destruct HSg as (HOK1 & HS10).
  (* [comment removed for export] *)
  assert (HK' : 2 <= K <= 571) by lia. assert (HK'' : 1 <= K <= 573) by lia.
  assert (PQH' : forall h, K <= h < 573 -> 0 <= arr_get (arr_set HP5 (K - 1) (arr_get HP5 1)) h < tsize t).
  { intros h Hh. pose proof (PQH h ltac:(unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia)) as X. rewrite bt_heap_get in X. exact X. }
  set (HP' := arr_set HP5 (K - 1) (arr_get HP5 1)) in *.
  destruct (BuildTree6u_6.f1_blk _ _ _ _ _ _ _ _ _ _ HH FC5 DP5 mc2 K (ds_bl_count ds) OL2 SL2 RFC6 LFC6 Hmc2 HK' R6 m6 m7 DL5 HP5
              HC6 HLOC6 ltac:(lia) LHP6 HF6)
    as (R7 & m8 & Hms7 & HC7 & HX7 & Hfr7).
  fold HP' in HC7.
  destruct (BuildTree6u_6.f2_fill _ _ _ _ _ _ _ _ _ _ HH FC5 DP5 mc2 K (ds_bl_count ds) OL2 SL2 RFC6 LFC6 Hmc2 HK' R7 m6 m8 DL5 HP'
              HC7 LBC0 HX7)
    as (R8 & m9 & Hms8 & HC8 & HX8 & Hfr8).
  assert (LHP' : arr_len HP' = 573) by (subst HP'; rewrite arr_len_set; exact LHP6).
  assert (Eh1 : arr_get HP' (K - 1) = arr_get HP5 1).
  { subst HP'. rewrite arr_get_set. unfold arr_inb. rewrite LHP6.
    replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia). reflexivity. }
  destruct (BuildTree6u_6.f3_blk _ _ _ _ _ _ _ _ _ _ HH FC5 DP5 mc2 K OL2 SL2 RFC6 LFC6 Hmc2 HK' R8 m6 m9 DL5 HP' (arr_fill (ds_bl_count ds) 0 16 0)
              HC8 HLOC6 LHP' RDL5 LDL6 HX8 ltac:(rewrite Eh1; exact Rh1))
    as (R9 & m10 & Hms9 & HC9 & HR9 & Hfr9).
  rewrite Eh1 in HC9.
  set (DL' := arr_set DL5 (arr_get HP5 1) (wrap16 0)) in *. set (BC' := arr_fill (ds_bl_count ds) 0 16 0) in *.
  assert (GI0 : BuildTree6u_7.GI F mem0 S p PBL ds sp t FC5 HP' DP5 mc2 K m6 m10 DL' BC' OL2 SL2).
  { split; [exact HC9|]. split.
    { intros i Hi. subst DL'. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range' 0); lia | apply RDL5; exact Hi]. }
    split; [subst DL'; rewrite arr_len_set; exact LDL6|]. split.
    { intros i Hi. subst BC'. rewrite arr_get_fill. unfold arr_inb. rewrite LBC0.
      replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true
        by (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      lia. }
    split; [subst BC'; rewrite arr_len_fill; exact LBC0|]. split; [exact ROL2 | exact RSL2]. }
  (* [comment removed for export] *)
  destruct (BuildTree6u_7d.g_loop _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K RFC6 LFC6 Hmc2 HK'' PQH' 573%nat K R9 m6 m10 DL' BC' OL2 SL2 0
              ltac:(lia) GI0 HLOC6 ltac:(lia) ltac:(lia) HOK1 HR9)
    as (R10 & m11 & DL7 & BC7 & OL7 & SL7 & ovf & E7 & Hms10 & GI7 & HR10 & Hovf & Hfr10).
  rewrite E7 in HS10. cbv beta iota in HS10. destruct HS10 as [HOK23 HLEN].
  (* [comment removed for export] *)
  assert (EGB0 : gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t
               = (if ovf =? 0 then U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2
                  else gen_bitlen_loop3 (Z.to_nat ML) (gen_bitlen_loop2 573%nat (U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2) ML ovf) t mc2 ML HEAP_SIZE)).
  { unfold gen_bitlen. rewrite !(bt_max_code ds t), !(bt_bl_count ds t), !(bt_set_bl_count ds t). change (MAX_BITS + 1) with 16.
    rewrite !(bt_heap_max ds t), !(bt_heap_get ds t). fold BC'. rewrite Eh1.
    rewrite !(bt_set_Len ds t), !(bt_heap_max ds t). replace (K - 1 + 1) with K by lia. fold DL'.
    rewrite E7. reflexivity. }
  (* [comment removed for export] *)
  destruct (BuildTree6u_8.h1_setup _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K Hmc2 HK'' R10 m6 m11 DL7 BC7 OL7 SL7 ovf GI7 ltac:(lia) HR10)
    as (R11 & Hms11 & HR11 & Hfr11).
  assert (HPH : exists R12 m12 DL8 BC8 OL8,
            gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t = U FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2
            /\ msteps s6u_segs (mkst R11 (if ovf =? 0 then ((waddr! (AddrU.f_build_tree + 0x804)) : word) else ((waddr! (AddrU.f_build_tree + 0x6f4)) : word)) m11 s6u_rom) (mkst R12 ((waddr! (AddrU.f_build_tree + 0x804)) : word) m12 s6u_rom)
            /\ BuildTree6u_7.GI F mem0 S p PBL ds sp t FC5 HP' DP5 mc2 K m6 m12 DL8 BC8 OL8 SL7
            /\ BuildTree6u_8.GCR S sp t R12
            /\ (forall r : reg, reg_in r CLOBI = false -> getr R12 r = getr R11 r)).
  { rewrite EGB0. destruct (Z.eqb_spec ovf 0) as [Co|Co].
    - exists R11, m11, DL7, BC7, OL7. split; [reflexivity|]. split; [apply mst_refl|]. split; [exact GI7|].
      split; [exact HR11 | intros r _; reflexivity].
    - specialize (HOK23 Co). destruct HOK23 as [HOK2 HOK3].
      destruct (BuildTree6u_8.h1_loop _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K Hmc2 HK'' 573%nat R11 m6 m11 DL7 BC7 OL7 SL7 ovf
                  ltac:(lia) GI7 ltac:(lia) HOK2 HR11)
        as (R12 & m12 & BC8 & E12 & Hms12 & GI12 & HR12 & Hfr12).
      rewrite E12 in HOK3 |- *.
      destruct (BuildTree6u_9.h2_entry _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K BC8 Hmc2 HK'' R12 m12 HR12)
        as (R13 & Hms13 & HR13 & Hfr13).
      destruct (BuildTree6u_9.h2_loop _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K BC8 SL7 RFC6 LFC6 Hmc2 HK'' (Z.to_nat ML) ML R13 m6 m12 DL7 OL7 573
                  ltac:(lia) GI12 ltac:(lia) ltac:(lia) HOK3 HR13)
        as (R14 & m14 & DL8 & OL8 & E14 & Hms14 & GI14 & HC14 & Hfr14).
      exists R14, m14, DL8, BC8, OL8. split; [exact E14|].
      split; [eapply msteps_trans; [exact Hms12|]; eapply msteps_trans; [exact Hms13 | exact Hms14]|].
      split; [exact GI14|]. split; [exact HC14|].
      intros r Hr. rewrite (Hfr14 r Hr), (Hfr13 r Hr). exact (Hfr12 r Hr). }
  clear HR11. destruct HPH as (R12 & m12 & DL8 & BC8 & OL8 & EGB & Hms12 & GI12 & HC12 & Hfr12).
  (* [comment removed for export] *)
  assert (HLEN' : forall i, 0 <= i <= mc2 -> 0 <= arr_get DL8 i <= 15).
  { intros i Hi. pose proof (HLEN i Hi) as X. rewrite EGB, bt_Len in X. exact X. }
  pose proof GI12 as (HCg & RDL8 & LDL8 & RBC8 & LBC8 & _).
  destruct (BuildTree6u_10.i_phase _ _ _ _ _ _ _ _ _ _ HH DL8 HP' (K - 1) DP5 BC8 OL8 SL7 mc2 Hmc2 RBC8 RDL8 LDL8 HLEN' R12 m6 m12 FC5 HCg HLOC6 HC12)
    as (R15 & m15 & FC9 & E15 & Hms15 & HC15 & Q2 & Hfr15).
  (* [comment removed for export] *)
  destruct HC15 as (HB15 & HRC15 & HAG15 & MF15).
  destruct (epi_blk R15 regs m15 (BuildTree6u_4.FRM_keep _ _ _ _ _ _ _ _ _ HH m6 m15 regs HAG15 HFRM6) MF15 P1 Q2)
    as (R16 & Hms16 & W2 & W1 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & Hfr16).
  exists R16, m15. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7|]. eapply msteps_trans; [exact Hms8|].
    eapply msteps_trans; [exact Hms9|]. eapply msteps_trans; [exact Hms10|]. eapply msteps_trans; [exact Hms11|].
    eapply msteps_trans; [exact Hms12|]. eapply msteps_trans; [exact Hms15 | exact Hms16]. }
  split.
  { (* [comment removed for export] *)
    replace (build_tree ds t) with (U FC9 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2); [exact HB15|].
    symmetry. unfold build_tree. rewrite E0. unfold BuildTree6u_1.X0. rewrite E1. cbv beta iota.
    rewrite E2. cbv beta iota. rewrite (bt_set_max_code ds t), !(bt_heap_len ds t), E4, E5.
    rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t). unfold SMALLEST.
    rewrite !(bt_heap_get ds t), !(bt_heap_set ds t). fold HP'. rewrite EGB. exact E15. }
  split; [exact HRC15|].
  split; [rewrite W2, P2; reflexivity|].
  apply (frame_fix R16 regs 1%bv); [exact W1|].
  apply (frame_fix R16 regs 2%bv); [rewrite W2, P2; reflexivity|].
  apply (frame_fix R16 regs 8%bv); [exact W8|]. apply (frame_fix R16 regs 9%bv); [exact W9|].
  apply (frame_fix R16 regs 18%bv); [exact W18|]. apply (frame_fix R16 regs 19%bv); [exact W19|].
  apply (frame_fix R16 regs 20%bv); [exact W20|]. apply (frame_fix R16 regs 21%bv); [exact W21|].
  apply (frame_fix R16 regs 22%bv); [exact W22|]. apply (frame_fix R16 regs 23%bv); [exact W23|].
  apply (frame_fix R16 regs 24%bv); [exact W24|]. apply (frame_fix R16 regs 25%bv); [exact W25|].
  apply (frame_fix R16 regs 26%bv); [exact W26|]. apply (frame_fix R16 regs 27%bv); [exact W27|].
  intros r Hr.
  rewrite (Hfr16 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr15 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr12 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr11 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr10 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr9 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr8 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Goal True. idtac "build_tree_run OK". exact I. Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem build_tree_run6u_ok : build_tree_run6u GenBitlenModel.bt_safe.
Proof.
  unfold build_tree_run6u.
  intros F mem0 mem S p PBL ds ra sp t regs HL HFS Hret HS8 HBR HRC HSAFE Hcf P10 P11 P2 P1.
  replace (zw A6U_BUILD_TREE) with ((waddr! AddrU.f_build_tree) : word) by (apply bv_eq; vm_compute; reflexivity).
  exact (build_tree_run F mem0 mem S p PBL ds ra sp t
           {| bth_ret := Hret; bth_L := HL; bth_FS := HFS; bth_al := HS8; bth_fr := Hcf; bth_br := HBR; bth_rod := HRC |}
           regs HSAFE P10 P11 P2 P1).
Qed.
End FXG.
