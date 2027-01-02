(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p CompressBlk6_1p SendTree6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SendTree6_2p () := KReplay.lz_vm "#$&pC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3D6P<SendTree6_2p3FXG4Walk5RREGS!un25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!xM>Z!x$?1Z02!s~>tC!ver;ds_bi_valid!t&V!va71p5K!vX<2eq00C8!u;UPropExec4getrK!znD!w%-!tL-4True01C9!tNT2E1:SymEx2Expr2zw!wk<3add!sC=mul!v6:x00I!v6U6CatSim6msteps00!x2[2DP5DPImg5psegs!wh`mkst!yb_6Segs6p7s6p_rom!zUl3TGT!{JmG!{J6!#5l+4bool00!z$Y9!z$%Tac6reg_in!u+mCLOBIK!u+A2!#3ke9TreeModel4toff!{w=sub!vCY7BitsLib3BRH!shY8DSLayout8dsl_SIZE!tu=pow!t3b=p_pending_buf!~c9or!yI[6MemRel;sub_franges!x4p5tsize!v><8eqb_spec!{w<7reflect!#;}=3eqb!zY,5Lists7ListDef6Forall02I!v=Y!|`%8sidecond!w,\!sn'c_denot!~>c3mkEC!vQ;3app!}a=list!#Ce-!sF81!#4/cNoVals!#7&lstF!vSdF0'K!xui1!#5aA1K!#II?5Instr;branch_!sx&!#?Cb4expr!xH>3nat!sEC!tTk!#Aaeed!~2C1!}B`9scs!}Ci=!t^%_of_rev!#Do73and01I!#E2<0C!sB78eq_ind_rC3!#F7$7tactics<f_equal_help!t@82eq01!#61;>pow_pos_nonneg!sN<:pow!sJ&I4!sJ&9micromega:ZM!s1';!s_%!v\$!#O[=!#3d$0K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4ki!#3j$!tXK!sQ77EnvRing5PExpr!vt8!sI22!sIE!t7F5!u,D3Op2!spG7K!v_A1!wF<8B!v8&!sH6!zs-CZ!sT$Checker_sound!sXA=!sX0C!z'<4find!#6Ji3!snj9!#5>b7pins_ok!{>=prod00I!t~i0K!t6A1C!#8n93nth!~HF8!sJF!{3J3!sqF3!uE<!#^H&2!t;I5!un,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#I#<;le_preorder!xv<:comparison!x4>!sL/!uq7!#9T:!vEE5Psatz06!sOK!tLO1!s{K5!sOK7!#5`D4!#B,dvv!~]c8vb_goals!xf<3nat!#\9W!#PN2;LmatchModel8pb_range!#cIr7tree_dl!s~s=ds_bl_!t+$fc!t+~_dl!y-d3vf!#ORc8f!y/&!sodrg!yx&!#IO^6region!#_'d;symex!#>U%!#R#mC!#Q;_9sym!#n{%1!vFasentry!#=FZ!t]5!#Xj`3run!wxd!uH$!t]%!#Xm;6length!#s}=N00C!#m@?;bv_unsigned!sPA5bv_eq!v7`7regs_ok!sk`6s_reg!}Xd7changed!sndsr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#W1^!v-+_log!zNA4BvWf!#V/9x!#Gy-!#W+1tra!wtb6sr_ge!#Ycc:!#o@$_sub!t{83not!#H\E7!#Z&75False00".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 80).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr80 : call_frame F mem S PB PBL sp 80 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 65536 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 80 <= sp <= 2 ^ 63 := proj1 Hfr80.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
(* [comment removed for export] *)
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.PURE PBL ds).
Local Abbreviation GI := (SendTree6_1p.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6_1p.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6_1p.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6_1p.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.KREGS S sp t mc).
Local Abbreviation HREGS := (SendTree6_1p.HREGS S sp t mc).
Local Abbreviation DREGS := (SendTree6_1p.DREGS S sp t mc).
Local Abbreviation GREGS := (SendTree6_1p.GREGS S sp t mc).
Local Abbreviation stF := (SendTree6_1p.stF ds t).
Local Abbreviation FRAME := (SendTree6_1p.FRAME sp).
Local Abbreviation cnts0 := (SendTree6_1p.cnts0 ds t).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [SendTree6_1p.stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; st_read
            | zcond_close
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6_1p.stF ds t) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_dbg DPImg.psegs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6p_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HP :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl DPImg.psegs _ _ _ t Har) as TDl; pose proof (arrays_fc DPImg.psegs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl DPImg.psegs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc'.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K2).

Local Ltac dregs H := destruct H as (HK & P8 & P15 & P14 & P18 & P9 & P19 & P20 & P21).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition RREGS (R : bvmap 5 word) (n c nl j : Z) (s : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.KREGS R /\ getr R 8 = zw c /\ getr R 15 = zw (n + 1) /\ getr R 14 = zw nl /\ getr R 18 = zw j
  /\ getr R 9 = zw (S + 2748 + 4 * c) /\ getr R 20 = zw (ds_bi_valid s).

Local Ltac rregs H := destruct H as (HK & P8 & P15 & P14 & P18 & P9 & P20).

Definition DP (plp : list (Z * expr)) : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.KP ++ [(8, EVar 39); (15, EAdd (EVar 38) (ELit 1)); (14, EVar 40); (18, EAdd (EVar 41) (ELit 1)); (9, EVar 41);
         (19, EVar 43); (20, EVar 44)] ++ plp.
Definition RP : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.KP ++ [(8, EVar 39); (15, EAdd (EVar 38) (ELit 1)); (14, EVar 40); (18, EVar 46);
         (9, EAdd (EAdd (EVar 32) (ELit 2748)) (EShl (EVar 39) 2)); (20, EVar 35)].

(* [comment removed for export] *)
Lemma rep0 : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> k + 1 < mn -> mn < 10 -> 0 <= mx <= 138 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0x12c)) : word) m s6p_rom)
    /\ RREGS R n c nl (k + 1) s
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL Hmc Hsp.
  intros regs m0 m s n pl c nl k mx mn (HB & HPu & HAG) HD Hn Hc Hnl Hk Hkm Hmn Hmx.
  open_br HB HPu. dregs HD. kd HK.
  run 30%nat [false] [RVal (EVar 35)] (DP [])
      [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; k; 0; mx; mn; SP; 0; 0].
  exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold RREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma repi : forall regs m0 m s n c nl j,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 1 <= j < 10 ->
  sb_room PBL s (BL c) ->
  let s' := send_bits s (BC c) (BL c) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x12c)) : word) m s6p_rom)
           (mkst R (if j - 1 =? 0 then ((waddr! (AddrP.f_send_tree + 0x15c)) : word) else ((waddr! (AddrP.f_send_tree + 0x12c)) : word)) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m' s'
    /\ (RREGS R n c nl (j - 1) s'
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HbC HbL Hmc Hsp.
  intros regs m0 m s n c nl j (HB & HPu & HAG) HRr Hn Hc Hnl Hj Hroom. cbv zeta.
  open_br HB HPu. rregs HRr. kd HK.
  pose proof (HbC c ltac:(lia)) as Vfc. pose proof (HbL c ltac:(lia)) as Vdl.
  assert (Efc : pb (ds_bl_tree_fc ds) c = BC c) by (apply pb_small; exact Vfc).
  assert (Edl : pb (ds_bl_tree_dl ds) c = BL c) by (apply pb_small; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - BL c) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|]; destruct (Z.eqb_spec (j - 1) 0) as [Ej|Ej].
  - run 80%nat [true; true]
        [RVal (EApp1 2 (EVar 39)); RVal (EApp1 1 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold RREGS; split; [kregs HR Hfr|]; repeat split;
            first [ bv_flush (20%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
  - run 80%nat [true; false]
        [RVal (EApp1 2 (EVar 39)); RVal (EApp1 1 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold RREGS; split; [kregs HR Hfr|]; repeat split;
            first [ bv_flush (20%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
  - run 80%nat [false; false]
        [RVal (EApp1 2 (EVar 39)); RVal (EApp1 1 (EVar 39)); RVal (EVar 47)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold RREGS; split; [kregs HR Hfr|]; repeat split;
            first [ bv_keep (20%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
  - run 80%nat [false; true]
        [RVal (EApp1 2 (EVar 39)); RVal (EApp1 1 (EVar 39)); RVal (EVar 47)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold RREGS; split; [kregs HR Hfr|]; repeat split;
            first [ bv_keep (20%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
Qed.

(* [comment removed for export] *)
Lemma rep_loop : forall jn (j : Z) regs m0 m s n c nl,
  j = Z.of_nat jn -> (1 <= jn)%nat -> j < 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  sbs_ok PBL s (repeat (BC c, BL c) jn) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x12c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0x15c)) : word) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m' (sbs_run s (repeat (BC c, BL c) jn))
    /\ RREGS R n c nl 0 (sbs_run s (repeat (BC c, BL c) jn))
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HbC HbL Hmc Hsp.
  induction jn as [|jn IH]; intros j regs m0 m s n c nl Hj Hjn Hj10 HC HRr Hn Hc Hnl Hok; [lia|].
  cbn [repeat sbs_ok sbs_run] in Hok |- *. destruct Hok as (_ & Hroom & Hok).
  destruct (repi regs m0 m s n c nl j HC HRr Hn Hc Hnl ltac:(lia) Hroom) as (R1 & m1 & Hms1 & HC1 & HR1 & Hfr1).
  destruct jn as [|jn'].
  - replace (j - 1 =? 0) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia).
    replace (j - 1) with 0 in HR1 by lia. cbn [repeat sbs_run].
    exists R1, m1. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1 | exact Hfr1].
  - replace (j - 1 =? 0) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH (j - 1) R1 m0 m1 _ n c nl ltac:(lia) ltac:(lia) ltac:(lia) HC1 HR1 Hn Hc Hnl Hok)
      as (R2 & m2 & Hms2 & HC2 & HR2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HR2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* [comment removed for export] *)
Lemma repx : forall regs m n c nl j s,
  RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 0 <= j < 10 -> 0 <= ds_bi_valid s <= 16 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x15c)) : word) m s6p_rom) (mkst R (TGT nl) m s6p_rom)
    /\ GREGS R n c nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6_2p ()) [] "#,8kp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8O1O1O1pB1!ta%3nS1?Q!s%'g004Lg005lf6f4f3f2f1f0O6g007DS1@g007_S1Ag008;S1Bf5O2S1CQ1Af5p,2mcO2O2Q1@Q!s:&g008YS1DQ11!s%'!u2&EO1S1FO1S1G!sZ,g0097S1Hf5Q1D!uo7!s%/:!u@%!s$1S1IO1S1J!tV/!su-!v|$KO1S1L!sH+AQ1Bg009SS1Mf5O1O2!s:$!s2$!s^$9O1S1N!sV&g00:oS1Op,1Sp,2spp,1t!uq$f<O5!sG%<>S1P!wB%<XS1Qf<g00=YS1RQ1!tY%!w{$Sg00><S1TO3S1UO2g00>XS1Vf9O1O3!tj$PQ1<Q1Qf<Q!sb&GQ!sU%WO2Q1Vg00?\S1Xf:!s|$3O1O2!sb=!uy%!w?$YO1S1Z!sr&[!sr$f8!s`C1Q!z0%\O1S1]O1S1^!sh&_!sh%7!sh@!s]$`!sX&a!sX$Q1XQ1Xp,1S!x^-1!s%-!s5%K!xV7bO2S1cg00@9S1d!sf$!tl$ef9O2!u}'!u@:!xp$fO1S1g!t^&h!t^&Mf6!t/$3!sj$!s$$g00@VS1iQ1=!s%$@g00A0S1jg00B3S1kg00C:S1lp,2fxf>!t9$;!uG72!s+'2!sA-2Q!tX%mO1S1n!uX/o!ui3p!t{&qf=g00D;S1rO5Q!tG'0g00EFS1sf:O1f=Q1rO5!wU$g00FSS1t!zq60f<f;f:O8!~}$5O1S1uQ1Pg00GbS1vg00HBS1w!t&$IIS1x!v,$JXS1yO3S1z!w$,2f1O2S1{Q1Qf@f1O2O3!#3j$i201rpB1120O2O2i211RpB0121O2f5Q!|X8>!|X$!t',?Q1U!yy%<!yy4?Q!{s&Q1Xf=!{n>?Q!{P';!sB7!{&&:!sB7!zl-cQ1dQ1ef<!y{5?Q!y]-9!y]3!sz0@!uG$S1|Q1Vf=!tA4@!uJ$S1}!uM&>!uM>@!uM$S1~!v=9@!uP$S20!uo9@!uS8=!uS5@!uS/:!uS1Q!|'-Q1jQ1k!zS+BQ1qfAQ!zg1Q1sf>O1!s>&!t`&!z]9@f?f>O8Q1uQ!z+,!y{$D!y{/!yv,!yq+0!u2,B!yU+?!uw4C!yU/A!w->C!yU+!sk8!yU&>!sB7!w$6@!w$5C!w$/=!w$3!sx-D!u%/B!u%>D!u%+@!sB7_!uE;D!u%8A!u%5D!u%/>!u%/!y%>FQ1qfE!y%6BO1!s>&!y%@DfCfB!y%8H!y%MF!vb/D!vb>G!vb+C!sB7!vb&B!sB7!vb6D!vb5G!vb/A!vb1!sv-H!tV+D!t:4H!tV+C!sB7!tV6E!tV5H!tV/B!tV,!x8>JQ1qfI!x86FO1!s>&!x8@HfGfF!x88L!x8MJ!v7+F!us4K!v7+!sB8!v76H!v75K!v7/E!v7/!st-L!t8+G!t84L!t88I!t85L!t8/F!t8'!wG>NQ1qfM!wG6JO1!s>&!wG@LfKfJ!wG8P!wGMN!uq+I!uq4O!uq8L!uq5O!uq/I!uq,!sr-P!sr8M!sr5P!sr/J!sr%!vc>RQ1qfQ!vc6NO1!s>&!vc@PfOfN!vc8T!vcMR!uS8O!uS5S!uS/M!uS'!vE-T!#Fi&L!#D\$21!sU$p,1S!sR=!#N_$4O1S22O1S23!sb&4!tb'p,1Sg00K8S25p,1tO1O2S26O1S27!s{>!#Fd'!#O\$28O1S29O1S2:!t0&;!t0,2mc!#7/+S2<O1S2=!u$@!sv%>O1S2?!sv&@!u$/!uO'!s%5FO1S2AO1S2B!#H0,2CO1S2DO!uz$E!tI;N!t9&F!t94!#IQ1!#Ic'1Q22!t/%G!t:,H!s1,IO2S2JO1S2K!whA!uf$LO1S2M!tS&N!tS&!u_42C!uO,O1S2OO1S2P!t,>!xl$Q!s}&R!s}&cO1S2S!s\=!wH%T!s\&!#BD$Q1NO1S2V!t:>EO1S2W!s\&X!s\&eO1S2Y!ydAY!uC%!#Qq%2!#8H$Q1`O1S2\!vZA!sa&]!sa&^!sa&ZO1S2_!tDAF!sa%!#Qs%2!}`'!wO$b!v;>!yw$c!s\&d!s\&GO1S2e!~2/!t<2!|:&f!s^&g!s^$g00LJS2hp,2sp!sP'm!sP%iO2S2jO1S2k!#K8-!s$1!#5X=VQ1qfU!#5X5RO1!s>&!#5X?TfSfR!#5X7X!#5XAE!u{,VQ!#4X>WQ24O2Q!#3s3WQ2;O2Q!#3-3WQ!~h$!}{4WQ!}m$!|v4WQ!|X$!|/4WQ!{q$!{i4WQ!{S$!{K4WQ!{5$!{,4WQ!zj$!zb4WQ!zG$!z?4WQ!y|$!yt4WQ!y^$!yV1WQ!y;$!xlA!sk-X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk7X!vkC!|W>ZQ1qfY!|W6VO1!s>&!tQ&!|W9XfWfV!|W8\!#?1LZ!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL7[!xLE!si-\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ7\!vQA!{u>^Q1qf]!{u6ZO1!s>&!tO&!{u9\f[fZ!{u8`!{uM^!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x27_!x2C!sg-`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v77`!v7?!{A>bQ1qfa!{A6^O1!s>&!tM&!{A9`f_f^!{A8d!{AMb!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp7c!wpA!se-d!uu:d!uu:d!uu:d!uu:d!uu:d!uu:d!uu:d!uu:d!uu7d!uu=!ze>fQ1qfe!ze6bO1!s>&!tK&!ze9dfcfb!ze8h!zeMf!wV:g!wV:g!wV:g!wV:g!wV:g!wV:g!wV:g!wV:g!wV7g!wV?!sc-h!u[:h!u[:h!u[:h!u[:h!u[:h!u[:h!u[:h!u[7h!u[;!z1>jQ1qfi!z16fO1!s>&O!z1?hfgff!z18l!z1Mj!w<:k!w<:k!w<:k!w<:k!w<:k!w<:k!w<:k!w<7k!w<=!sa-l!uA:l!uA:l!uA:l!uA:l!uA:l!uA:l!uA7l!uA9!yU>nQ1qfm!yU6jO1!s>&!yU@lfkfj!yU8p!yUMn!vz:o!vz:o!vz:o!vz:o!vz:o!vz:o!vz7o!vz;!s_-p!u#:p!u#:p!u#:p!u#:p!u#:p!u#7p!u#7!xy>rQ1qfq!xy6nO1!s>&!xy@pfofn!xy8t!xyMr!v`:s!v`:s!v`:s!v`:s!v`:s!v`7s!v`9!s]-t!te:t!te:t!te:t!te:t!te7t!te5!xE>vQ1qfu!xE6rO1!s>&!xE@tfsfr!xE8x!xEMv!vF:w!vF:w!vF:w!vF:w!vF7w!vF7!s[-x!tK:x!tK:x!tK:x!tK7x!tK3!wi>zQ1qfy!wi6vO1!s>&!wi@xfwfv!wi8|!wiMz!v+:{!v+:{!v+:{!v+7{!v+5!sY-|!t1:|!t1:|!t17|!t11!w5>~Q1qf}!w56zO1!s>&!w5@|f{fz!w57p+01A!w8M~!um9p+01@!up9!sA&!us4!s>&!uv1!s]1A!sx=A!sx:A!sx/!vn=p+01CQ1qp+01B!vt6~O1!sA,!vw?!tB$!uA$f~!v};E!v}L!te%!uk<D!uk:D!uk1!s[1E!s[:E!s[,!vFAG!vF&F!vF5!t~$!vI%F!vIHE!t}$!s]%!vL:I!vLPG!uT:H!uT,p,3HLbg00Lgp,1F!ti%1pp,3PBLO4!u#$!$Nb%p,1SO2S2l!s5$!$$`&MiO2S2mg00O1S2nQ2fQ1DQ2BO1S2oO2S2pO2O2S2q!sq/g00ONS2rp,1p!$OW'XQ!s7'!tL&2S2sQ!sf%!$Gl$P[Q1AQ2mQ!s`12s!ti%!sM'Q5S2tp,1F!$#A-m!sT%!#Eh%!sF&2JQ2f!s80!$L|5!$#O+O2Q1eO3!sd+!t}1!#?9,S2u!yMAL!yM&K!yM9H!yM%K!yMHJ!y/$!s]%!yM:N!yMD2qQ2up,3Hsp!wl&2i!t;$O2S2vQ1A!#{~$2!s6$wO2p,3Htt!x?'!$-$-2Q2>!$%n-xQ!$-p-y!sY'X!s=+!$0z$g00R>S2z!sQ'O2!$+@0!$O$0!$+=$!s$1S2{O2S2|!tc-3O1Q!sy,S2}!uO$!s7&!$$f&!$P0,2L!sw1~!x;$30O2S31!uk%mc!{w-2mcO2S32Q1HQ2<!t9/33O2g00S!wE$MQ1B!s5$T3S34!wc$?!s>+3g00TVS35!sP,O2Q!s5%N!s5$Q1vQ!s]/O!s]$!ywAV!yw&!$#|4vQ1<f2!$S'3!$S-1!s;/n!w25!v?&36!$&B$37!$S{6!s/+!$SO238!s]&9n010!s#$20000!u#,!{ZCTp+01Sp+01R!{Z;!$%qB1!vo,P!vo$S3:g00U3S3;g00UTS3<g00V\S3=Q1k!tD$g00WbS3>!tw$g00XfS3!$`E%YCS3@Q1?p,1SQ!s0$Q1B!s/4M!x-$O1!s6&26!s/%!uP$!s1&+0!sg'!uU$!s1,Q!s}=!s/42j!s^,P!sC+g00YcS3AQ1?O1O3S3BO3!s$?g00ZCS3C!s0$[JS3Dp,2ds!{K$2S3Eg00\WS3FO4S3GO3S3Hg00][S3Ig00^cS3Jg00_CS3Kg00`5S3Lg00a=S3MQ!s%~!s%<g00a\S3N!zB%OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vg00b;S3wQ1BO1O4S3xQ3AQ3<O1!#>H%?g00cCS3yQ3GQ3vO2Q!s1&!sY&2O3S3zeQ!{I,!sD$xO4eg00dGQ3<Q3HO2S3{O6g00dhS3|!sQ0@!sI$!tF+O3S3}O4S3~eQ3~g00eoS40!sJ$!t1'UQ!|O%VQ!|J$Q!|EKP!|ECT!s1,!|P5!|ETQQ!|,CQ3CO3Q3EQ!{h$41O3S42Q3}f0O4Q!vE+UQ41Q!v2$43eQ43g00g=S44!#Bp/WQ21O2S45!$6~9!sJ&4O2S46Q27O3S47!sG6;O2S48Q2=O3S49!sG6@O2S4:Q2EO3S4;!sG6FO2S4<Q2KO3S4=!sG6NO2S4>Q2PO3S4?!sG6RO2S4@Q2SO3S4A!sG6UO2S4BQ2VO3S4C!sG6XO2S4DQ2YO3S4E!sG6[O2S4FQ2\O3S4G!sG6^O2S4HQ2_O3S4I!sG6aO2S4JQ2bO3S4K!sG6dO2S4LQ2eO3S4M!sG6gO2S4NQ2kO3S4O!sG51!u]$PQ1Vp+01T!|%$4Q!sN6WO2S4R!$FH%!#;H$!$X\-S4S!s[6!ux$T!t'&!yE$S4U!sN6_O2S4V!sN&R!sN%W!sN6!v-$X!$Ln-!u+$Q!#IH$2fO2S4YO2O2S4Z!sl%[!sl6hO2S4\!$M3$p+01QO1!sS%]g00gXS4!w^$!tb$`O2S4!tD$bO2S4cO2S4!w:$eO2S4!t>$!w$$!sy$iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2foQ44Q47Q4pfk!s1$9Q4ofg!s1$;Q4nfc!s1$=Q4mf_!s1$?Q4lf[!s1$AQ4kfW!s1$CQ4jfS!s1$EQ4ifO!s1$GQ4hfK!s1$IQ4gfG!s1$KQ4ffC!s1$MQ4ef?!s1$OQ4df>!s1$QQ4cp+01D!s4$SQ4bp+01@!s4$UQ4af{!s1$WQ4`fw!s1$[Q4_g00h4S4q!v}$!$QK/!yd%!wP$rO1!sF$PQ1<f0!x'3UQ!wx%O1O3i221bpB0122g00hRQ1?!t$'VQ4rQ4Zg00hoS4s!s@%!#Al$Q1VO2g00iI!xs$oO2Q1HQ1B!x~$!#G&$!s<0pO2!#BM'!se$A!sS'S4tQ4^g00j1!sq%f1O3pB0000i232Ha!tj$3Q!sM$!s^'!su/123Q1Ti247__sat81pB2124i25!s7&2!s7$5S4u!sh$!#9P$Ag00jUS4vO1g00kAS4wQ!s3'aS4x!#;g$l?S4yQ1?f!vs$zf1g00l]S4{!#A^$4S4|g00m;S4}!s8$g00mYS4~g00n=S50!s;'nhS51g00oGS52Q52g00ogS53g010GS54!t<$112S55Q1?Q!s+$g011US56!u$$3O2S57g0128S58!s9$bO2O3S59g012[S5:!s_$!sA%eO2S5;Q!sb&!$K~%2S5<!#CA$13>S5=!t4%Q59Q!sb&<g013eS5>!sp,!wg$5?!%$z&3!}k%!s$$4g014HS5@O7g014hQ!ud&Q5!tz$Ag015Jf0f2Q4sQ1vQ3JO2S5B!zQ$vg016<f0f2O2Q3JO3dg016h!#<_$f1O3O4S5Ci264__ff!x,$6i278__varmap!s8$7i285__wit!s5$8i294__x1!yF$9i2:4__x!#IK$:!xd&1P!s+$XQ1Xf0!v`$S5D!$Zo%!#Pg%XQ!s8$f1!|1'3!yy$9!s+$:!#K%$!#<v$2i2;7__arith!tP$;i2<;liafast_de!tt%!}:%?!|X%O3eO8Q4XfsO6!~-$]Q4^frQ1TO4!s$I!#6X+45Q1VQ3y!#Ai%W!#AiQQ!#AiBU!#At>!#AiSR!#AiQ5EQ3LQ3mO1S5F!$lj246!uq&!sL&qO1S5G!sL48!sL+g017GS5H!sT$rO1Q3w!#<8'1S5IO2S5J!sf4:!t4,5HQ5FQ3wQ2D!|X%K!sT4<!sT7I!sT%L!sT4>!u8-wQ2OO1S5M!sL4@!sz61b!sz%N!sT4B!sz01NO1S5O!sL4D!sL1eO1S5P!sL4F!sL1`O1S5Q!sL4H!sL1ZO1S5R!sL4J!sL1LO1S5S!sL4L!sL1GO1S5T!sL4N!xh1!#O-1uO1S5UO1S5VO1S5WO1S5XO1S5YO1S5Z!st4P!st1tO1S5[!sL4R!wL03LQ3sO1Q!yL%\!sT4T!sz-v!sD4V!u63!ti%]O1S5^!sT4X!xn1Ng018OQ5[Q2fO2O2S5_!sY4\!t/1pO1S5`!sL&4^!#bf+!s$AS5aeQ5aeg019WQ5E!#3h%@g01:_S5b!#:=$;?S5cO2S5dg01<GS5eQ1?Q5cQ1LQ5FO4Q3@Q5dQ!s=+23Q5G!s=6:Q5J!s=6?Q5K!s=51NQ5L!sT6MQ5M!s=6QQ5N!s=6TQ5O!s=6WQ5P!s=6ZQ5Q!s=6]Q5R!s=6`Q5S!s=6cQ5T!s=6fQ5Z!u\6SQ5[!s=6GQ5\!s=6ZQ3v!s=6^Q5^!s=6`Q5_!s=6gQ5`O4Q3AQ5dO1!#7T@!s$,S5fO3S5geS5hQ5gQ44Q1@Q2lQ1Hp!$kC6!s%~!s%IIO1!s$~1S5iO1S5jO2S5kO2S5l!}T$!#g?%Q1BO2S5m!#G>%!sM%nO2S5oQ1@Q!s+%!sS,Mp!#NZ%2S5p!sZ$!s8'Q2MO2S5qO2S5r!s[026O2S5sQ1HQ26!t0&tO2S5u!sM&32!wb$!$r2&!v7+!#f`$]!uC1vO2S5wO2S5x!t4/p+01VO2S5yQ1H!s3$Q!sQ%zO2S5{!sQ3UO2S5|!sQ&UQ1NO2S5}O2S5~!sQ3TO2S60!sQ&TQ1JO2S61O2S6!#wI$@Q!v\+!u4229!u/-63O2S64O2S65!s^4!sz$6O2S67Q1@Q!sH6LO2S68O2S69!to/Q2jO2S6:!v{$j!v{%6;O2S6<!u>3SO2S6=!u>&SQ!t^%>O2S6?!tB$7!sW/g01<gS6@Q1?Q3NQ3CQ1BO4S6AO2S6BQ1HQ6!#pZ&5i!uV%CO2S6DO2S6E!tp0!sk&MQ3NO1!sp,FO2S6G!sp$FQ!sc%HO2S6I!sc7O!s^,!vI$K!s^$J!s^&!v:$M!s^7P!s^,NO2S6O!s^$N!s^&PO2S6Q!s^7Q!s^,RO2S6S!s^$R!s^&!y$$U!s^7R!s^,VO2S6W!s^$V!s^&XO2S6Y!s^7S!s^,ZO2S6[!s^$Z!s^&\O2S6]!s^7T!s^,^O2S6_!s^$^!s^&`O2S6a!s^7U!s^,bO2S6c!s^$b!s^&dO2S6e!s^7V!s^,fO2S6g!s^$f!s^&hO2S6iQ4!tY$!zH$kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73Q44Q2lQ5kQ4uQ4^p-0!u1$AQ4vO1Q!#S\%Q!#SL$!s]$4Q!#S3'1=CS75!#PH+1Q52!s%$3g01=gS76!sB7Q4~!s=854Q1!#Ra'BO2S77g01>KS78Q57O4Q5@O7S79g01?2S7:!sk7f3O6S7;O7g01?VS7<Q52O1Q79O8Q5AQ5C!#QC$!#Q7$!#Q-$!#P~&=4__p!#Q4$=S7=!v#&!xA'f0O2f!$$^&B!v$%>!#Wj,!#Po$=S7?f!#Xl$!%$I;!#5B$GO!#9n27@O2!#|t$7Ap,1Sf=O3!#QN$!#Q?%!wf?!w\,Q!wW9Q!wR:7;!wUB!#Vc$7!w^&7@O2O3Q78Q!#Ve%?Q10Q2BO1O3S7B!wk+CO7Q!wC'!t-A7g01@8S7D!t0&5jO2S7E!sp&!w}C!wu%!wr+f1!wB%f0Q!vm+O2Q1Hf1!t#$!ww5f0Q2l!w57O4S7FQ44Q5oQ72!s/$mQ5ng01@_S7G!t>$Ag01AM!s1+BBO3S7H!~P%7IQ4sg01Bgg01CMO2S7JO4S7K!sz'1Q!s2&rQ70!s/$pQ5q!xT%Q7=Q!y`+M!#<E$1Q1NO2!s5,p+01N!y9~!y9M7!x~$!}n%NO2S7L!x+'!xsLQ!xn+2MO2!xk^f0Q!%[W&Hf!#BD$!xc8!#7N$!vk+!vwBO4S7M!wj$uQ6~!s/$sQ5t!w6+!tR'?Q3@Q4vg01D3S7Ng01D_S7O!#N,$EHS7P!sJ$OO2S7QQ!s?$Q!s:&!#>/$O2!s6'!vg$RO3S7SO3S7Tg01F1S7UO2!xH'O3S7V!#7H+|!xMZ!#74E2xO2!xR$<!~?+WQ!#7#94O6S7X!xh-!z'R9!t#;5O6S7Y!yiK7!zS%!#4l'<O3S7Z!u5+[O8!ytH:!yz%i2>4__p!#bl$>!x_0!#8o$2xf1O2f!$Bk%7>f4!#je'1Xf2f3O2!#j`0!#bt-!zS%!s+$>f0Q7AQ31!$5Z'p,1Sf:f=O6!~H8!tZ1!zA,Q7NQ!z7'F]S7\!s1%GF!sK$eO2S7]!z%'QO2S7^O3S7_!zR'\!s+$!sH+PO2S7`O3Q7TO3O3Q!zE1!zB,xQ1?!s+'yQ1?f4O2S7af2Q!#k9+7bf!#?6&3O2S7cO4!zxw!xo&!#ja$!%@u%2S7d!xq&!#;<F7d!#5+&!%A1'7eO3Q7D!s~'7O2S7f!#5D'S7g!{][!{Z96O6S7h!}pY!{a%<!#m4&;Q7f!x&%!#7R&2{!#6h'S7i!tQ;7O6S7j!#7r/!uQh8O6S7kQ!#>hL7ZQ7DQ!#>X'S7lO8!}|Ki2?4__x3!s4$?i2@4__x4!s4$@!#9<%!~8$i2A4__p!sN%A!|m9!#D@'2O2S7!#Q$$Xf2!y;,!{=%n!~i$f5!sV'!sI$dQ1ef4O2O2!wD$f6!#:H$@f8!sJ+!#@F0Q1Xf3f4O2!#@M0!#3M<?!s+$@!#3Y-!s+$Af0Q2lQ30Q2y!$?t'!#VC$!#3p/9f:f=O:!#;C0Q44Q5xQ6}Q44Q32Q5w!#@5133!sq$!$A<$!#<%0S7o!#4[1!vo,!#:]f7X!#F?I!}q+!#:c+p!{;]Y!s@<!}e<7j!txB<!}R-~O2S7q!tx+rO7!#B,X5v!~C-s!#;<P!#;4%!{r$i2B4__p!|B%B!x:61@f!zo'0!{r-!#w=%@f4!{t'f6Q1Af2!uY$!s$%Q1Hf2!tx$!#;hF!{5%!s+$Bf0Q2}Q2|Q2yQ32!{>1f9f:O8!{/6{Q6|!s/$yQ5z!#H>3p+0!%RP%O2!s2%+01R!{:3t!{:5!#3-/!#<r0Q7`Q7T!#;~Czf1Q!#;U]7Y!#8`I!{p'!#;S'S7u!{p]!{V?!s@;k!#89AdQ78Q!{e-v!{e2!#9xg9O6S7w!#LJG!#39+x!tT/s!#9xL!#9p$!|f5!|^%i2C4__p5!s4$C!yl<1@f3!|r&1!|r-2O2S7y!#9f+f6Q1@f7Q1Af3!#3P%z!|x'@f9!}5$!#Eh$Q1Hf3!}07!#9Q<!}<6!s+$C!#Mk&!|C$O2S7{!}R=!sJ$f9f:!|k%;!}\6~Q6{!s/$|Q5}!}\8WQ1G!}Z%Wp+01Q!#Rj~!#RjWG!#R$+!#7`O!#SF+!#R_YG!#R_+1N!#R_>!v[$!vb=!wQ%62Q6z!s/$0Q61!wQ3!#mT%1JO2S7|!s3$p+01P!wT~!wTP!#;O&1J!#;O,}!}|/}!w,VHf0Q!&49&!w,$J!w,:5y!v1;!v{&5Q6y!#\L%64Q7IQ!#[m$~!sC$7Q6x!sC'6!sC+80!s`'wQ!sO&9Q6v!sO'8!sO'!s@$<Q6u!s/$:Q6;!wMy!#V@FiO2S81Q!#fI-Q7;!#T|Og01Go!xE&81O3S8!#[oYQ1AQ2i!#fP0Q2hf1!tu&3!#a_:w!$\_%3Hsp!#3t~!#3tP!#eM'!vlK82!#M`/!#3lY!#Kj+83!#e3=v!vR<!z_&?Q6t!s/$=Q6>!#3d7UQ1L!#4S$Up+01O!#3a~!#3aWL!#87Y!se%63!#cx^Hf0Q!&A%&Hf1!st$!#488|!v`;!wO&7Q6sQ!#3b%EQ6r!s/$BQ6DQ!#ie&Q7HQ6AO4!#3d+IQ6q!s/$GQ6H!sN1F!sN/MQ6p!s/$KQ6L!sN1J!sN/QQ6o!s/$OQ6P!sN1N!sN/UQ6n!s/$SQ6T!sN1R!sN/YQ6m!s/$WQ6X!sN1V!sN/]Q6l!s/$[Q6\!sN1Z!sN/aQ6k!s/$_Q6`!sN1^!sN/eQ6j!s/$cQ6d!sN1b!sN/iQ4^!s/$gQ6h!sN1f!sN'!$DLJS8!s72!#z1-g01HRS85!$D]%X!$D]QR!$D]BVQ!$Dh=Q!$D]RS!$D]Q86Q3mO2S87!#4@%7Q5j!#Fo%!#}++85Q86Q3nO2S88!sO&8!sO>oO2S89!sO&9!sO>pO2S8:!sO&:!#o%$!sO8qO2S8;!sO&;!sx>rO2S8<!sO&<!#Tt$!sO8sO2S8=!sO&=!sO>tO2S8>!sO&>!#p3'!sO5uO2S8?!sO&?Q!&N/,!sO15UO2S8@!sO&@!#4u$!sO8VO2S8A!sO&A!sx>WO2S8B!sO&B!sx>XO2S8C!sO&CQ!&OY,!sO2YO2S8D!sO&D!w7=5]O2S8E!sO&E!tI=3MQ5]O1S8FO2S8G!sW&G!uK=3MQ8FO1S8HO2S8I!sW&IQ6C!sW>HO1S8JO2S8K!sW&K!sWAJO1S8LO2S8M!sW&M!sWALO1S8NO2S8O!sW&O!sWANO1S8PO2S8Q!sW&Q!sWAPO1S8RO2S8S!sW&S!sWARO1S8TO2S8U!sW&U!sWATO1S8!ys$W!sW&W!sWAVO1S8!yR$Y!sW&Y!sWAXO1S8ZO2S8[!sW&[!sW'!$GsL!s$/S8\eQ8\eg01IV!t4$@Q5bg01J_S8]Q1?O2S8^Q5eQ!s4$Q3mQ5jO4S8_Q3@Q!s@0n!s@&`!s@4o!s@&a!s@4pQ2MO4S8b!s@4q!sZ&c!s@4rQ5vO4S8d!s@4s!s@&e!s@4tQ1NO4S8f!s@4uQ1JO4S8g!s@35UQ63O4S8h!s@4V!sZ&i!s@4W!sZ&j!s@4XQ1LO4S8k!s@4Y!u`&l!s@4]!st&m!s@38F!tP&n!s@4HQ6CO4S8o!s@4J!s@&p!s@4L!s@&q!s@4N!s@&r!s@4P!s@&s!s@4R!s@&t!s@4T!s@&u!s@4V!s@&v!s@4X!s@&w!s@4Z!s@&xQ3AQ8^O1S8y!#=:@!s$9S8zO2S8{eQ8{Q44Q1!#pa+Q!%#,,Q3Nf0O4S8|!}0&|!#6b%S8}i2D1xpB112D!sb$!sh;!$&2$!sm%~!sm&~!sm'9!#GG$DS91!sk@O!sf$92!sf%92!sf+3!sf'4!$<r$95O2!#|T$K>S96g01LV!%%L,f0O2Q8}epB012DQ44Q91Q95Q1?Q!sS$Mn!sS$!t~$2Q90!sO/4!$i0%!sO$OL!sO03!sO'!#DV&!uD2g01PjS97!#D$%Z!#D$QT!#D$BX!s1,W!s1,VQ!#D$XU!#D$Q98!y?%3S9!#C0%99!wh&!y7997Q98!y1-3S9!#C@%9:!s_GO!sZ%!#CK%9;!sZ1!#8d&S9<eQ9<eg01Qo!w@&Y!w@RS!w@C!w55!#HM,!w@TT!w@QQ!~~23NQ1J!s=6!$KO%!sB8O!s=%!#3N'2S9=eS9>Q9=Q1Tg01S8!%%a%Y!wB$A!#;r$TAS9?Q1vO2O1S9@O4S9AeS9BQ9Ag01UGS9Cp,2fxQ1kg01VSS9DQ3a!u`$vQ3JQ3AQ1!$5V$9E!s3$>Q5cO1O1S9FQ5fQ8zQ9@p+01[Q!wrKU!wrCY!s1,!|?5!wrTV!wrDS9GQ3C!ws%Q1p!%=J%ZQ1rg01W`S9HQ3wQ36O1S9IQ3@Q5cQ3L!$PC%!s4+!$9K%!s9'5Z!sB-P!sP0Q!sK,N!s/'O!s/'P!s/'[!s/'_!s/'F!s/'G!s/'J!s/'K!t,'v!s8'\!s/'L!s/'M!sJ'!%3|$!t_-`!t_,`!s=-b!sK0c!s40d!s40e!s40f!s40g!s40h!t9,Q!s/'R!s/'S!s/'T!z~$c!$_@L!s$;S9JQ3Ag01XiS9KO1Q8HQ!|h%!#DT'!#DC'!#D2'!#Cy'!#Ch'!#CW'!#CF'!#C5'!#B|'!#Bk'!#BZ'!#BI'!#B8'!#B#'!#An'!#A]'!#AL'!#A;'!#A&'!#@q'!#@`'!#@O'!#@>'!#@,'!#?t'8x!s/&!#3}-6C!#3}<!sB8O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=%!#H$X!s$cS9LQ3AQ9?O1!#<Z$Q9?Q9?!#<U$M!sA2!s%&cQ1?O2Q8]O2Q5c!sQ%NO9S9OQ3}Q4s!#=H$YoS9PQ4w!%CO$2S9QQ5eQ!s9,Q!sU$O4S9RO2Q1PQ9Qg01[8S9SQ1kQ!#=V%JQ9EQ9Fg01\9Q1p!#=A$g01]EQ1?Q9GO2Q9@O5S9TQ!%Db&8Q9RO3dQ5Bg01]eS9UQ16f0O1Q16f1O!#Ip$PQ16f2O1f1f0O!%]f$?g01^CS9Vf3f2O2Q!s/$!%FS$9W!#j}$!sN%Q9V!&{g$!s/%0O2!sh&6f3O1!sA$!%P7%S9XQ9W!sB&4O1!t$$!sB&g01^m!'0`%3f0n20!%Qt&12!s-%0i2E2b!$J_$Ei2F2b!$\Y$Fi2G1n!s1$GS9YQ!uW49XpB112E!s+$F!s+$GS9Zf0Q1;Q1qQ1VQ1pO1S9[Q!%7I%p!wI%!uR$!sK%!uT$Q1;Q9[O2O3dO4i2H1HpB212HS9\!'2n,L!%V;-g01_QS9]!#G#%\!#G#QV!#B3BZQ!#B>=!#B3SW!#KAR^g01`VS9_Q9OO1S9`!yU%@Q1u!v_$vQ!'&>$1aZS9ag01bbQ5fg01cjO2S9bQ9`O2O2Q1yO3S9c!$}Y%!%Ve'^!z/'d!#r-,0!vu%dmS9e!#GB%[Q9^Q9OO4!%ZJ4\!#C~%[Q1rO5S9f!%ZM-VQ3yQ!u;$f1S9g!u;&hO2O1g01g3S9iQ9^!se$g01h:S9j!sJ&kO3!%YB%!#L\$!z=$1O!%lg0!xe+]!xeRW!xeC[!xp?!xeTX!xeSlQ!xX0!x#5_!x#'m!x#2Q!wz+\Q9l!wz:]!wz&\!wz&n!wz5lQ!wm%Q9iQ9l!sv&!w[9!%`Z@^!t:&!&Np$S9o!t:-37!s@,!uc&!%^s;\!w]$!wW$!%^s:!&O>7S9pO!%my/!yP1_!yPRY!yPC]!s1,\!s1,[!yPZZ!yPSq!yPCa!yP'r!yP<^Q9q!yP:_!x<&^!x<&s!yP5q!yP/!sS&!yP4!wJ0`!wJRZ!wJC^!wU?!wJT[!wJStQ9`f1!wJ6Q!#=x$!wP&b!wP'u!wP<_Q9t!wP:`!wP&_!wP&v!wP+1!wP't!wP/t!sv&!wP1!}rAb!t2&!&QI$S9w!}r4a!}rH`!tJ$!w`$!}r;!&Qo7S9x!}r0!yH+b!yHR\!yHC`!s1,_!s1,^!yHZ]!yHSyQ9`f3!yH86!yH-e!yH'z!yH<b!v@&c!v@R]!v@Ca!vK?!v@T^!v@S{!{m:c!za&b!za&|!za+4!{m'{!{m/{!sS%!{m4!w>47!w>-f!w>'}!w><c!w>&d!w>R^!w>Cb!wI?!w>T_!w>S~!w>:d!w>&c!w>%:0!w>+!%O[&9~!w>/~!sS%!w>0!#4'@f!t0&!&Vg$S:1!#4'3e!#4'Gd!tH$!vi$!#4':hf1O2S:!#4-4:3!#>z0!y919!y9$:2O3S:4!y0<f!y0&g!y0Ra!y0Ce!s1,d!s1,c!y0Zb!y0R:5!y0:g!w~&f!w~&6!w~+!%RL&:5!y0-:5!sS%!y02!v_-g!v_&h!v_Rb!v_Cf!vj?!v_Tc!v_S7!v_:h!v_&g!v_&8!v_+9!v_'7!v_/!{r$g!v_/!|gAj!t-&!&YE$S:9!|g4i!|gHh!tF$!vg$!|g;!&Yk7S::!#=l0!xW'i!xW&j!xWRd!xWCh!s1,g!s1,f!xWZe!xWS;!xW:k!wO&j!wO&<!wO+!%ZH&!v-%k!v-Re!v-Ci!v9?!v-Tf!v-S=!z|/=!ux%!z|0!vG3l!vG&k!vG&>!vG+=!vG$6O1S:?!sH,O3S:@f0!$$C&!su$!s[4!v|'l!v|Rf!v|Cj!w/?!v|Tg!v|SAQ9I!v|+A!yV&AQ9KO1O3S:B!w+<m!w+&l!w+&C!vO+>Q!v|%!s@%!~-'ef0O1Q:@Q9YQ!#`|&37Q:?!#`t%36!#`t137!#`t':?!#`t%!#`o$!#3>&R!sM$6!#}0$i=S:D!s7%O2dO3Q:?O3Q!%s\$:!%r`$!u93o!u9&n!u9&E!u9+@!#4b$n!u8+0122S:Ff1Q37f0O6!ss5n!ss&!&an$S:G!ss+?!#5~%!&b0&g01i`S:H!#6s<20!ss&o!ss&I!#6s3o!#6sGn!tF$!wS$!#6s922!#6s8J!#6s&f@Q4!#4<&!v@/!tV&n!tVC@!tQ,p+01kO8S:K!tY1QfB!#Ge+21!t_5S:LO2S:Mf0Q44Q:KQ:L!tc$!'ef6@O5S:N!t]$!t+%|!%~P%l!{8%!&$M-!'c:%!wc&!&#p/:P!sN-~!si&k!sA%Q!s>&2!%y~$!%Cr$:RO2S:SO2S:TO2Q!&-s,f@!&-p$:U!'>p:@!&-m$:V!&-m$:W!sD3;O2S:X!&-j$:Y!sD3@O2S:Z!&-g$:[!sD3FO2S:\!&-d$:]!sD3NO2S:^!&-a$:_!sD3!uJ$`!&-^$:a!sD3UO2S:b!&-[$:c!sD3XO2S:d!&-X$:e!sD3[O2S:f!&-U$:g!sD3^O2S:h!&-R$:i!sD3aO2S:j!&-O$:k!sD3dO2S:l!&-L$:m!sA0gO2S:n!&-F$:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:uO2S:vO2S:wO2S:xO2S:yO2S:zO2!#3\%!#@C$o!'D:%!&$&-!xS'!#3>$p+01HQ:Uf8Q21!%y3%1wQ2!#8g$uQ1_Q3AQ1u!y]%{!#^1$!%vN$:WQ:z!t=34!t=127!t7/DQ:Vf8Q24!t7-4Q!s|2YQ:y!s|3;!s|2=!s|/@Q:Xf8Q2;!s|-;!s|3[Q:x!s|3@!s|2E!s|'f{Q:Zf8Q2@!sy-@!sy3]Q:w!sy3F!sy2K!sy+wQ:\f8Q2F!sy-F!sy3_Q:v!sy3N!sy2P!sy+sQ:^f8Q2N!sy-N!sy3aQ:u!sy3R!sy2S!sy+oQ:`f8Q2R!sy-R!sy3cQ:t!sy3U!sy2V!sy+kQ:bf8Q2U!sy-U!sy3eQ:s!sy3X!sy2Y!sy+gQ:df8Q2X!sy-X!sy3gQ:r!sy3[!sy2\!sy+cQ:ff8Q2[!sy-[!sy3iQ:q!sy3^!sy2_!sy+_Q:hf8Q2^!sy-^!sy3kQ:p!sy3a!sy2b!sy+[Q:jf8Q2a!sy-a!sy3mQ:o!sy3d!sy2e!sy+WQ:lf8Q2d!sy-d!sy0!sp1g!sp2k!sp+VQ:nf8Q2g!sp-g!sp-O4!s$;Q:Ne!u1$OQ:T!t?21U!#4o3+01m!#4p0\Q1|f8Q1!yz-1!yz4PQ:S!t'3W!t'3!#<`%n!#<`0!t8,XQ1}f8Q1W!t8-W!t83QQ:R!t83[!u=7l!t'1TQ1~f8Q1!zC-1!zC/g01j:Q!#=s'!#In'o!#InQi!#InBm!s1,l!s1,k!#InYj!#InPg01jXQ9JQ1_!um$1!#@W&f<Q1_O!#:D$<!#@l'2S:|O6!w8-!s>%!xE3B!w1,Q:|!sA%!sR,!sG'eQ1QfA!tH$f0O6i2I1ApB212I!zj,Ke!#DP$f:f1g01k\f1Q:{Q1xQ5Bf0O5O2i2J2Hr!t;$J!s+$0O4S:}O4O4i2K3Hms!sz$K!#JP$i2L4__rc!s4$L!sV$Ki2M4Hinv!s4$Mf1f0O2n211100001012!$-o%!sF$Hi2N3Hf!t?%N!sSEO2H!++h$O!sRC!s+$1!sL'0!sL-12D000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc0!s4$Ui2V3Hs!v$%Vi2W3Enl!tR$Wf0O1g01lgS:~Q3:O1Q3;!&R3$Q3IQ1yQ3KQ3v!&Rn'4S;0Q!&SI+:~Q3zO1!&R~2;0O4eQ3{O6Q!&Rl6!si,O3S;!s{$2eQ;2Q!&Rg$42Q;1!&P25!sP%3eQ;3Q!%}<'5lQ73Q!%c&-!%b::!%]QB!%@HB!s/%QQ7RO3O3S;4!%@V1S;5!%@Y6!%Ud-7cf3!%UZ,;6!s5/!%A$Cg01m@S;7!%-<U!%TV$\O2S;8Q5=Q7!%-<&O6S;9!%?7ZWQ!%\x/!%]yTh!sd\!%06DQ;8!%5?&;:Q7j!t9/[!%@@$!%@Ba!%@$5PQ1?f2Q!&i+$1mdS;;!$;}%;!%|I$AQ2xf2O2!%^X$@Q7mf6!s0%1Cf8O!%^l,4f5O2!%?x9!#S&&!%?~Af0Q7|!%_/$p+01V!%RB05f:f=p+01P!%RG0!%Q^;!|'<!%^e1R!%p'$!sB%_Q;4O3!%IkB!%^L$!%^v35O2f5!|0,!|<PQ!{>F!%]>[!%IJ<iQ7k!%Hs^w!%[R0!sdQ;:!%I\::O6S;=!t#/!%[~%!{lV@i2X4__x!%Hv$X!|$6B!%R|:!|714!|7$Q!|2'!|/&1Bf3O2Q!%[<%!%IW,!%[x$!%IJ$!sP%!sF$dQ1e!|:%!%\<$8!sM':!sJ+!%\</!t3'8O2f<!t7+5!}>$!%\M;!}-C!%\Y$X!}:5!s+$B!}@%!%\h&!}C&!%\m<5!%\o$!}S%>!}S/!%0?$!%\t1!%\J6!w;0!#:84!s+$;6!%ha-f1!s2,!|jD!#9{\8O2S;>!#9{3?!|?[YQ!%]W^!%TeX!%\w3!#:[t>!#:['@Q7w!%Su5!%Swf!s+$!%So<;<!%]I$!%S\&!%SW&@f8Q!%SR,Q1Cf!$n;$f4!%SL<!#:RI!|>%!s+$C!|D&!%SE+!|G6!|:%!|8%<!|86!%]}0!%]H9!#4P2!#;#2^!#D5,S!#:lD!#Cy/af4!|r-!|~1!%]}F!|$]hQ!%]g^!{f@!#:[<!%]:`;@Q!#:D0!u&Q!#;B8;O6Q!%]H7!#;BV!|YAi2Y4__p6!s4$Y!y|B!#;K$3!#;K3f5Q!%pF&!|{&!%]F&4!%gU/!#:g&6O2f;!sV%=!sL$!#;T%1Hf5!}FC!#:pB!}R<!s+$Yf0Q7{!}[Ep+01X!}`-p+01RO?!}e2!%C?3!%3+%Q!%&D%!$vP$9BQ9AQ!$ur+Q!$um-1y!$um,;AQ!$u`3!$sV;Q!$sQ%8O1S;BQ9J!#{W&Q8HQ!$b0,!$ax,9NO9S;CQ;1Q4sQ!$aC3!s@$O4S;DO!$aC%Q!$a>1!to%!$`v/;D!$`v$Q!$\}<Q9]Q9^Q9_Q;CO1S;E!$ZN7Q9aQ9bQ;EO!$Z:';FQ!$Y{3Q!$Yv0;C!$,['!$Y\7Q9g!tD&G!$<e'!$YR$Q9j!s@&HO!$YMH9lQ!u20;FQ!$ViB!tm/!$VO7!te-!$VO%!t]:!$4m5!$V509p!$V5-!$U7:9q!u:5!$RSA!u:/!$R97!u:-!$R9%!u:4!tL'tQ;E!$Ol,;FQ!$OOB!tL/!$O57!tL-!$O5%!tL2!vX7w!vX4!$Ns'!$Mu49yQ;E!$KP,;FQ!$K3?9{!u+0!$HL7!u+-!$HL%!u+4!t:+!$H/>9~!t:/!$EH8!t:-!$EH%!t:0!v>6!$E-0!v>$!$E-'!$D,4;FQ!$Cq?:5!tr0!$A27!tr,!$A2&!tr2!$A2/:7!sx0!$>K7!sx-!$>K%!sx-!uj79!uj4!$>1'!$=3<:;!tX0!$:L4:=!tX/!$8#%!tX0!s`%!$7028O1S;Ip!$7e-;J!$7eD:AQ;B!t=$!$5'2!$4i/!t$%!$4i6;J!$4i/9Q;IQ4!$4i$8O!$4i19!$4i';I!$4i=8Q1TQ!$4d%8!$4d$;I!$4d';IQ!$3x$9!$3x,!$3^0!wS$!'nh'!$3Y4!$3?0!sT$!$3?'!$2AF!sX$!$2A':Mf0Q!#kj$!uD$!#kc%!s+$!#k[%!s+$M!#jRGN!sLH!#kFc!tl$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sp$Wf0O1n10212212001021112P1112G!sN$!'&\$0!$G\@R!#?v%!+ZJ5p+01N!&G{$!+ZPDp!#BB&O!s]%!$G`9!+Z\Aei2Z4Hmc'!u1$Zi2[4Htt!s4%[i2\4Hsp!s4%\i2]2_!vs%]i2^3HS'!s3$^!w$7!wN%i2_3HL!sf%_i2`2K!tG%`i2a3K3!$xe$a!sf+0!x69i2b3K3!s3%b!t;=!sS'c3K!#IJ%c!sSEd3K!#I}%d!sSEe2K7!s2$e!sREf2K!#J?$f!sREg2K!#_M$g!#t,Dh3K1!tS%h!sSEi3K1!tT%i!sSEj3K1!#x2$j!sSEk3K1!x:%k!uVEl3K1!xZ%l!sSEm3K1!s3%m!yo?n3P2!sM%ni2o2P!x`%o!u0+!yb<p3P1!x`%p!t[Eq3P1!&7n$q!sSEr3P1!x6%r!sSEs2P!tT%s!sREt2H!#6=$t!v0?u3Hb!#{9$ui2v2Hj!s2$vi2w3H!#xW%wi2x2Hc!s2$xi2y2H!%&m$yi2z3HR!#{J$zi2{1s!s1${i2|1!sn%|i2}2!sm&}i2~1!sl%~!s+$Gi301mpB0130i314reg!sg$31o").
Qed.

(* [comment removed for export] *)
Lemma rep_arm : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> k + 1 < mn -> mn < 10 -> 0 <= mx <= 138 ->
  sbs_ok PBL s (repeat (BC c, BL c) (Z.to_nat (k + 1))) ->
  let s' := sbs_run s (repeat (BC c, BL c) (Z.to_nat (k + 1))) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m' s'
    /\ GREGS R n c nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HbC HbL Hmc Hsp.
  intros regs m0 m s n pl c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hmn Hmx Hok. cbv zeta.
  destruct (rep0 regs m0 m s n pl c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hmn Hmx) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (rep_loop (Z.to_nat (k + 1)) (k + 1) R1 m0 m s n c nl ltac:(lia) ltac:(lia) ltac:(lia) HC HR1 Hn Hc Hnl Hok)
    as (R2 & m2 & Hms2 & HC2 & HR2 & Hfr2).
  assert (Hbv2 : 0 <= ds_bi_valid (sbs_run s (repeat (BC c, BL c) (Z.to_nat (k + 1)))) <= 16).
  { destruct HC2 as (_ & (HBI & _) & _). destruct HBI as (Hbv & _). exact Hbv. }
  destruct (repx R2 m2 n c nl 0 _ HR2 Hn Hc Hnl ltac:(lia) Hbv2) as (R3 & Hms3 & HG3 & Hfr3).
  exists R3, m2. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
  split; [exact HC2|]. split; [exact HG3|].
  intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Walk.
End FXG.
