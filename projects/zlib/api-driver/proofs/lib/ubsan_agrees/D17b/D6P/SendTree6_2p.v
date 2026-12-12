(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p CompressBlk6_1p SendTree6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6_2p () := KReplay.lz_vm "#$M\C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6P<SendTree6_1p2CI!ud25Logic3and00C9!t6U2E17BitsLib2BR!tx\2DP5DPImg5psegs!yY>Z02!v-m4PURE!umZ6MemRel9!s7$_out!wmnGI!ssm5DREGSC56Stdlib6ZArith6BinInt1Z2le!w4@1!s`>t!sB<3add!z$82ex00I8!uSU6CatSim6msteps00C!sjV8PropExec4mkstK!~yD!#46,!u9-4True01!wh`6Segs6p7s6p_romC<!x\i2p3FXG4Walk5RREGS!wJ:q!#5L=4bool!~k\9SymEx2Tac6reg_in!{/nCLOBIK!u-A2!y-agetrC!#8<e9SendModel4BINV!#97s7tree_id!#8kX!t%36ZIface3ar!ush!tx6fc!t#zdl!uwn7arr_len!tzt>ds_pending_buf!yxhTree!yx$9!v#$lens!u-t;ds_bi_valid!t't9!t'%buf!#9=<pow!tFt:!wS,!#A$a3BRH!siZ8DSLayout8dsl_SIZE!soc=p!yy/!#8G8or!#8#[!#@}%;sub_franges!v\b6BR_out!unc;dsl_scalars!src:dsl_array!sqd9dsl!wW$A!w7a6mappedC!#I,7notK!#L+B2!wmb8BR_cells!u>a4cell!t{<3nat!#O8-!sE71!tOa5!u;%!#8|qge!{#[7TreeMem9!z-%!#:hi!#8e+4tof!#9`q5tsize!ufjfcK!#AL{3!|=86eq_ind!#9d;>pow_pos_nonnegI!#Is<0!sj<:pow!sf&!#F$<list01I4!sj&9micromega:ZM!s1';!t#%!v5$!#H|>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#P\3!uq31!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#Og:1!#M_A1!t:A=!t:0C!yw<4fin!#:[88!}D%_!#K9t=ds_bl_!#J>&!#E3;mul!#QTmKREGS!#5rY:!#S<$Expr2zw!u$=sub!w},5Lists7ListDef6Forall02I!#;lY!tQ%8sideco!#aE]!so+c_deno!#;eZ!#VG+3mkEC!#>X;app!#6gA2!tPd6NoVa!#>zX!yC93stF!v6eF0'K!x[j1K!#lO?5Instr;branch_!sX$4K!{Qd4e!#7&$!soj2!sok1!vtk5!~mfed!#Fu`<cell_read_a!#f-<6modulo!sF=of_n!sf>9mod_small!#?4E8!sJF5!#<BH3!sMI5!#=[D7!#ao_3rdn!#NHC1!#vD:?!s<26BvBase=bytes_le_to_Z!#8GB1!#7V`9scs!#7Wi=!t`%_of_rev!#?h73and!u$\!t8,7pins_ok!#E'<prod00I!~xj0K!t7A1C!wk:3nth!{\F!{57!#J2:2!{aD5Psatz06!sOK2!tLN!#Fr6!#Jr+3!sD@1!v$F!u'L5!sOK7!~bE5!x,,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#6A;;le_preorder!{6<:comparison!zK>!sL/!#L-E4!#:Eevv!~'d8vb_goals!ut<3nat!#oXh;LmatchModel8pb_range!#KO~_fc!w+e3vf!#62d8f!w,&!#6|drg!sp$!#K8`6regi!{5$!smh!#;Ma7flat_ok!#K7<snd!t1a6sok!t0@fs!#<rd8!wb&!xTe;symex!#VL$!#LpoC!x_a9sym!$5V%1!#Ipj9!{1bsentry!#?V[!uP5!#T3a3run!xoe!uK$!t_%!zs<6length!$:#=N00C!$0@?;bv_unsigned!sPA5bv_eq!~Gbregs_ok!~&c_reg!#6Iechang!#OR[!so-sr_pins!uMa5sr_i!#5=binv!v~d4s_pc!sia9mem!#LG_!v2+_log!zWA4BvWf!#eI9x!#J<-!#d61tra!wyc6s!#t;$3!tn%7tactics<f_equal_help!ytd:!$7:$_sub!#8YmTGT!#e^mG!$@=?8eqb_spec!#E;;7reflect!#rC=3eqb!#^oS!#LdF7!#sz75False00".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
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
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.PURE PBL ds).
Local Abbreviation GI := (SendTree6_1p.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6_1p.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6_1p.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6_1p.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.KREGS S sp t mc).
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.VB in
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.KREGS; repeat split;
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
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.KREGS R /\ getr R 8 = zw c /\ getr R 15 = zw (n + 1) /\ getr R 14 = zw nl /\ getr R 18 = zw j
  /\ getr R 9 = zw (S + 2748 + 4 * c) /\ getr R 20 = zw (ds_bi_valid s).

Local Ltac rregs H := destruct H as (HK & P8 & P15 & P14 & P18 & P9 & P20).

Definition DP (plp : list (Z * expr)) : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.KP ++ [(8, EVar 39); (15, EAdd (EVar 38) (ELit 1)); (14, EVar 40); (18, EAdd (EVar 41) (ELit 1)); (9, EVar 41);
         (19, EVar 43); (20, EVar 44)] ++ plp.
Definition RP : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.KP ++ [(8, EVar 39); (15, EAdd (EVar 38) (ELit 1)); (14, EVar 40); (18, EVar 46);
         (9, EAdd (EAdd (EVar 32) (ELit 2748)) (EShl (EVar 39) 2)); (20, EVar 35)].

(* [comment removed for export] *)
Lemma rep0 : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> k + 1 < mn -> mn < 10 -> 0 <= mx <= 138 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0x12c)) : word) m s6p_rom)
    /\ RREGS R n c nl (k + 1) s
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6_2p ()) [] "#-uzp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1CQ!s%4g005mp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsf9f8f7O9g007:S1Dg007US1Eg008WS1Fg009_S1G!uB-1!s+1!s%2!sM/!ul&HO1S1IO1!s$/S1J!s71O1S1KQ!t76!s/%JO1S1L!sW3MQ!th9!sO4N!u|<f9f8O;Q!up$:=S1O!v;/8O3g00;LS1Pg00<T!sa1O3S1Qf:f9O3O2g00=aS1R!sI%2spp,1tp,2mcf<f8f7f6f5f4f3f2O<!t<%?1S1Sg00?MS1Tf9O2Q1Sf9!sY$O2O2Q1DQ1SQ1Tf8O2S1UQ1Sf8!uf$!w2+!v~&VO1S1WO1S1X!s_+Ug00?kS1Y!sZ&2!s%@;!vN1!vT'ZO1S1[!sz%UQ1Yg00@GS1\f9!sz$3O1O2f7O2Q!t5/!{v$]O1S1^!u;/:!uV%:!sM'!wr+!{u$_!tC,`O2!vl$@dS1aQ1>!s%$Dg00A>S1bQ!zQ$BBS1cp,2fxfEg00CDS1dQ1<!u`:!z`;!ts$eO1S1fO1S1g!u{7!tb%hg00CgS1iO3S1jfCg00DCS1kO5Q!tV'0Q!tQ31!u[-!t`5f!t<;O1S1lQ!t9%mfCQ1kO5O3!uy%EOS1nf0fAf?f>Q1\f=!wO,S1ofBO6Q16Q15O1S1pg00FhS1qg00GBS1rg00GbS1sf0g00HjS1t!w/$J:S1uO3S1vQ1q!#4+$JZS1wf2f!s}$xQ1wfGf1O2O3!#4'$i201rpB1120O2O2i211RpB0121O2!sH%!s+Mf0Q1EQ1FQ1KQ1MQ!}`?;f:!}`$Q!}[1;O3Q1PQ1Qf=f<O3!z3&!sI0<!sI+>f=O3Q!}]8@f<f;f:!#5h$f6!}]$!z{&=!z{%=!}S6<O2S1yQ1Sf<Q!}6-yQ1Yf<Q!|L'yQ1YQ1of;!|;%<Q!|'1>!t-%>Q!{d%Q!{_-Q!{Z$!y}+IQ1jfGQ!z93m!s:&!y?$Q!y:$EfCfBQ1\fA!}c-FO6Q1pQ!xY'Q!xK%K!xK/!xF,!xA_!wE0>!wE+Af@!wE;Cf?f>f=!wK'!wE/@!v=%@!wE6?O2S1zQ1Sf?!wE/zQ1Yf?!wE+z!wE$\f@!v%-!w:$!sK$!wQ0A!t:%A!wQ&f9!uB2H!}B'K\S1{!zX&I!sh$g00LoS1|Q!}%$NJS1}g00OYS1~fJf0O2Q1~!sk%0O2S20O3i222t'!w8$!tQ%|!w^$}g00Q2S21!s]&21!s]-!wo%!sW'q!#=}$RKS23!s1%S^S24fIO1O2!#:E&g00U>S25!s<%!yxBNQ1jfL!yx6L!yx3JfHfGQ1\fF!vu-K!yx8P!yxAf0Q!vj+KO!v%0Q1~fM!u|%0!up0!sF'21!sF'!v85Q!v3$Q24fL!v-/Q25!s7%!yF+!t;-N!t;BN!t;EM!t;3!s7$!w<@RQ1jfP!w<6P!w<3NfLfKQ1\fJ!w<-O!w<8T!w<E!uo-P!uoBQ!uoEP!uo3P!uo'!sq1R!sqEQ!sq3!s7$!v`>VQ1jfT!v`6T!v`3RfPfOQ1\fN!v`-S!v`8X!v`M21fT!uMET!uM3!s7$!sO6U!sO3UO1!ut>ZQ1jfX!ut6X!ut3VfTfSQ1\fR!ut-W!ut8\!utE!u'1W!u'3XO1f=!~:,Y!ua&!#6k%g00VVS26fZ!u{%SQ!s2%!tg$9O1S27!yT+!sY,X3S28!sY'YQ!s2%g00YNS29!#B^&!#GA$2:Q27O2S2;!#9+/g00YkS2<!tF-!s2$!u0&!#5xB_Q1jf]!w26]!w23[fYfXQ1\fW!w2-\!w28a!w2E!u4&Q26f\!vO-\O1Q!vG5Q28f]!vB-]O1Q!u}2Q2<!sI'S!s2&!ux1!st1^!st-^!st9^!st-^!st/!vl>cQ1jfa!vl6a!vl3_f]f\Q1\f[!vl-`!vl8e!vlN8f`!uP-`!uP9a!uP-a!uP/p,3HLbg00[G!#F8$!#P0/4!vc/p,1SO2S2=!s5$\p,1Sg00\JS2>O2S2?Q29Q2!#M7$!#JZ$WO1S2@O1S2AO1S2BO2S2CO2O2S2D!t#/g00]SS2Ep,1pO1O2S2F!t1%Q!s:'!t~'S2GQ2CO2S2HO2S2I!#@D$^aS2J!uS$?!sX+!ud&G!u'%O2S2K!sS%_;S2Lp,1F!u9&!t~$f!tE%!#T>$8O1S2N!x#%!sQ5!#NX4!s2/4O1S2O!}s%P!#L}%2QO1S2R!#M5'2!vd$TQ2:!t2A1Q!s[/UO2S2V!sE$7O1S2WO3!s`'!vD23!{f%S2XO2S2YO2S2Z!{#>hQ1jff!{#6f!{#3dfbfaQ1\f`!{#-e!{#8j!{#D2DQ2Z!uu$IQ2Y!tn>lQ1jfj!tn6j!tn3hfffeQ1\fd!tn-i!tn8n!tnE!te%DQ2KQ2X!tn>pQ1jfn!tn6n!tn3lfjfiQ1\fh!tn-m!tn8r!tnEKQ2Xg00`!#Q4Ipfofd!#ZZ&aKS2[!s^/fp!sU'foO8!sK%bWS2\Q1F!sB%fo!~l%25foO1!sH%cbS2]!sH'p!sH'1P!tT-fp!#K7&dlS2^!sr%Q2>!{a&^fp!z}4!#Tr$f1S2_!v2$A!sq'0O1g00fJS2`Q1@O1S2aO3O1S2bQ!sQ'!vW$1Q!s?%!v\%i231x!va$!|#&!s$'!tO$!u|1q!u|+p!u|$Q!uw%!s=$fp!uw+p!uw$Q!ur%q!sV&!ur6q!u\+q!um3q!um7Q!u@/s!u@4!u;5!zU>uQ1jfs!zU6s!zU3qfofnQ1\fm!zU-r!zU8w!zUE!vo1s!vo+r!vo/t!vo$s!vo+s!vo/t!sV$s!vo7t!v^+t!vo3t!voDv!voH!tq'u!tq$t!tq+t!tq/u!tq$t!tq7u!t`+u!tq3u!tqDw!tqD!x`>yQ1jfw!x`6w!x`3ufsfrQ1\fq!x`-v!x`8{!x`E!vM$w!vM$v!vM+w!vM/x!vM$w!vM7x!v<+x!vM3x!vMDz!vMF!t\$x!t\/y!t\$x!t\7y!tK+y!t\3y!t\D{!t\B!x%>}Q1jf{!x%6{!x%3yfwfvQ1\fu!x%-z!x%7p+01@!x+E5fz!v;/|!v;${!v;7|!v&+|!v;3|!v;D~!v;D!tP'}!tP$|!tP7}!t?+}!tP3}!tPC!v,'!tS=!wf=p+01BQ1j!sj$!wl5!s=,!wo-}f{fzQ1\fy!wo-~!wo;D!woE]Q1F!t8$!v>$~!v>6p+01A!v0'!s3$!vD2!s:$!vGGC!vGB!tG6B!t3/B!tG6B!tGGD!tG>!wfAF!wf&D!wf9D!wf2!tt%!y&$~Q1\f}!wl,!uw$!wo;H!#NXD!v83D!u|/E!v86E!v8GG!v8@!sq'F!t,6F!t,GH!t,<!w=AJ!w=&H!w=9H!w=6!{+$D!w+$Q1\p!|j%!wC/G!wC;L!|4E!uh$H!u|6I!u|GK!u|>!so'J!soGL!so:!vkAN!vk&L!vk9L!vk6J!uf%+01G!vk&F!vk1K!vk;P!vkJL!ufGO!uf:g00fl!#KgG!uv$p+01Mp+01B!#Kp&h4S2c!#5P%NQ2Mg00i7S2dQ!s%7g00iVS2e!#S8$fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lQ2<!t=$O1O5!xL$!t5,!#T9%!#_b$mQ2l!uy+!sQ42TQ2fQ28!sq;2VQ2hQ26!sF+g00j5S2n!sH,!t%&!w}'!uA$e!w4'g00k9S2o!#c$$!sl'2O7!#<#/!t>'OQ2MQ!uQ+N!t^4OQ!uE@O!uE0!se8!uE-!sF%!u@+O!u@BQ!u;/N!u;/!{{AS!{{&Q!{{9Q!{{6Op!y^'L!{{&K!{{1P!{{;U!{{E!v''Q!w20P!vK4R!w2AR!w20Q!sF7!w2-Q!w21R!w2OQ!w21!t2-S!tqAS!tq0R!sF7!tq-R!tq1S!tqOR!tq,!x{AW!x{&U!x{9U!x{6S!uz$p+01P!x{&O!x{1T!x{;Y!x{MU!vhAV!vh0U!sF7!vh-U!vh1V!vhOU!vh/!t0-W!tP0V!tP4W!tP0V!tP1W!tPOV!tP'!x8A[!x8&Y!x89Y!x86W!uW$p+01T!x8&S!x81X!x8;]!x8MY!vG0X!vG4Z!vG0Y!vG1Z!vGOY!vG,!t--[!t-0Z!t-1[!t-OZ!t-%!wMA_!wM&]!wM9]!wM6[!u3$!v<$!wM&W!wM1\!wM;a!wMM]!u}0\!u}1^!u}O]!u}%g00lLS2p!si&_p,!~x%^p,1tfVO6!t,,_Q1\!#oG+mUS2qp,1tO1O2S2rQ2:O2S2sQ2WQ2fg00nhS2t!sG%!tG'1!t$+O2!tK%10<!t+&`!tH'_g011ES2ufW!tL/`!#?e'qQ2u!tC%v!t;%Q2t!s9$!t5&1~!t|%2u!t4%Q!uT+a!t2'`Q2ufX!t,/aQ1\Q2v!u<$!s|8!u3%`!s|+g012`S2w!#~c$!t+'tO2!s7$!s}'cQ!v0'Q!v'1!$1l$xO7i241a!xY$4f!$22'!sp%S2yf|!w%&!ty-b!sz;Q2y!uf%!tc$!u}%b!u#$!tb0d!#pb6!$A?/1!$A<$2z!$?d,2{!s/'|O2S2}!tP&1!$EP-7O1S2~O1S30!sQ$31Q2xO7!uT+!$5?%!ta$S3!{{$B!x;%6!vQ0!t''3!uO'32!uO-!w4%c!uO5e!x2$}!zH%33!sk-!tS/!w%&!tS&4f~!tP4dQ!sc0!tP%4!xc&3<Q2:Q2BO2Q1YQ1T!yH%!#yH%!s<-CO!$;h/!sH'!ti$5g013dS36g014@!sv%f1O3pB0000i252H!y%%5Q35Q36!sc'!sz/125Q1ii267__sat81pB2126i27!s7&2!s7$7S37!sh$Cg014dS38g015DS39O1g0160S3:Q!s3'PS3;Q1Cf1O2S3<g016nS3=Q1C!sE$7LS3>g0180S3?!s;'8[S3@g019:S3AQ3Ag019ZS3Bg01::S3!$P~$1:eS3D!s1%;HS3E!}]$3O2S3Fg01;kS3G!s9$!$I{&!z'+3HO2O3g01<NS3IQ!sk$!s+'FQ!s\%!zO$3JO3S3K!s9'!w,$LO3O4g01=5S3M!x'$=UQ!u1&Q3BO2S3Ng01>7f0f2g01>iS3OQ1rg01?CS3PO2S3QQ1q!s9&cf0f2O2Q3PO3dg01@O!u&$Tf1O3O4S3Ri284__ff!w?$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xX$;!sr$q!s+$\f0Q3HO2!#6n$f0!uX&S!uM$O3!xk$;f0p,1SO1i2<7__arith!s}$<i2=;liafast_de!tI%=!t%+!~W$3HO2S3TQ33!vz$@nS3U!vq$!$1h$!{n'gf0!{m2g01ALS3V!|P$O!y=$WO7i2>1z!u<$>f1Q3Tf0!|\/fQ3T!sm,3WO7p,3HspQ1!$$v$GQ1gO1S3Xp,2spO2S3YQ!$D5%!$$c$3Z!$&n$tt!sY-!#4f'!s+%HO1S3[!#4],3\Q!#:=,3]!sa'!s=,g01BkS3^!tj$!#6F%!#DN$G!$$Z6!s+$!$$R$!s$1S3_O2S3`!tk-3O1!sy-S3aQ1S!#7R+!#61%!#6u-_!sw1bO2O2S3cO2S3d!us%mc!t-'T!$Fn%S3e!$F>$!s6$!#?Q+S3f!tK0gO2Q1Dg01CHS3hp!$H13p+01l!#CT$!#?~%w!s9$Q1dQ15Q2N!$Q+$3iO2g01DXS3j!xE$O1!#A6%!s[61X!s[&kO2Q3j!#AF%!#}v,O1S3l!sf>!wI%VO1S3mO1S3n!sv&o!sv$p+01e!tN@!sf$!#:%$pO1S3q!sf&r!t^/!$%F,!ssB!sp%s!sk&t!tS+d!s^B30O1S3u!s^&v!s^+c!u3CeO1S3w!s^&x!s^+b!s^%!ts:zO1!sX&y!sX+gO1O!#}w3!#Fx>n!#Fx%l!#Fx8l!#Fx5!sV$h!t<$!vx&fQ!#Fx/k!#Fx920!#Fx@p+01XQ!zs;n!zs5oQ3i!uq+i!w'7oQ!zR1k!zR1z!sX8!z4,h!sz:!yn0g!ynAoQ!yX-g!sH:!yB,f!sH:x!{q3!sE1!xq,j!xq7!su020!vV/j!t?620!vV2l!vV1{!sX8o!wR@20!vV&l!sA8t!w;@20!vB/g!sH:x!vd3!sE1!vB,k!vB3!|3@22!|3%20!|38!s=&!|31n!vT$!t:$!va&j!|31o!|3;4!#pjD!uM-2!x9/l!v673!x92o!x91|!sX8o!szD!x9$z!sA8t!w-1!sH6v!z<A3!x9/i!x943!x9/n!x95!ss14!uv120!uv1}!tM54!uv/m!to74!uv&{!sA8t!v[A4!uv/k!sH:x!v@3!sE1!uv,o!uv1!{/A6!{/&4!{/94!{/522!vR$!yO&!yW$n!{/023!{/;8!{/P6!wm22!t4,S3~!vD77!wm-20!sH:!wm$|!sA8t!vb1!sH6v!y|1!sH6x!y>3!sE1!wm+22!wm3!sq18!uB/1!t;78!uB&}!sA8t!v#A8!uB/o!sH:x!ud3!sE1!uB,3!uB/!z/A:!z/&8!z/98!z/66p+024!t6$Q3~p+027!yx;<!yxP:!w&/3!u{7;!#=p023!#=p?2;!w>/!sw;v!xq1!sH6x!xg3!sE1!w>,6!w>1!so1<!u224!u2A<!u2/4!sH:v!uTA<!u2/2!u24<!u2/7!u2,!yHA>!yH&<!yH9<!yH6:p+028!t4$!us&6!#3C,4!sJ$;!yZ;@!yZP>!w++4!|w8?!vu/7!sH:v!x@1!sH6!vu,5!vu4?!vu/:!vu/!sm1@!tY/8!t77@!tY/7!sH:x!t{3!sE1!tY,;!tY'!xNA!$8P%2!$8P82@!xN6>p+02<!t2$!xN&:!#9y0?!xK;D!xKPB!vP/:!v-7C!vP/!sH;!vP,9!vP4C!vP/>!vP,!sk1D!t5/;!t57D!t5/:!t54D!t5/?!t5%!w]A!$8G%2!$8G82!$8G52Bp+02@!t0$!w]&>!w]1!$8M:2H!w]PF!v+/=!v+7G!v+/=!v+4G!v+/B!v+'!si1H!si/>!si4H!si/C!sE%!vm?!$7w%2!$7w82!$7w52Fp+02D!t-$!vm&!$7w02!$7w:2L!vmPJ!u`/@!u`4K!u`/F!w47L!#W&&^!#V}$41!sV%,1S!sU@GQ2OO1S42!s]&3!s]$Q2rO1S44!s_@1IO1S45!s_&6!s_%3fO1S47!s_@3[O1S48!s_&9!s_%!#ov,!%2402A!#_},4:O1S4;O2O1S4<!t4=27!t+&=!uF&TO1S4>!uFA_O1S4?!s_&@!te&!t^44:!#a_/4AO1S4B!t$A4O1S4C!t$&D!ta&}O1S4E!s_AHO1S4F!s_&G!s_&7O1S4H!s_AVO1S4I!s_&J!s_&WO1S4K!s_A2Q3m!uO%L!sd&M!xH&sO1S4N!sdA1!sd+O!sd&P!sd&nO1S4Q!tJC1W!sd%R!sd&S!wL&^O1S4T!{-A@O1S4U!s_&V!s_&XO1S4W!|]2!y<+:!sT&X!sT$g01E]S4Y!#in$3XO2S4ZO1S4[!#ZZ2!s$,!#3x@!$A+%2!$A+82!$A+52Jp+02Hp+02!$A+%2!$A+02!$A+:2!$A+BM!uz0NQ!#3%AOQ!~k$!~c7OQ!~M$!~E7OQ!~/$!}R7OQ!}D$!}<7OQ!|~$!|U7OQ!|?$!|77OQ!{y$!{q7OQ!{[$!{S7OQ!{8$!{07OQ!zm$!ze7OQ!zJ$!zB7OQ!z+$!y|4OQ!yn$!yTA!sq1P!w:=P!w:=P!w:=P!w:=P!w:=P!w:=P!w:=P!w:=P!w:=P!w:=P!w:=P!w::P!w:C!}fAR!}f&P!}f9P!}f6Np+02Lp+02K!}f&J!}f1O!}f;T!#>`OR!y1=S!y1=S!y1=S!y1=S!y1=S!y1=S!y1=S!y1=S!y1=S!y1=S!y1=S!y1:S!y1E!so1T!vu=T!vu=T!vu=T!vu=T!vu=T!vu=T!vu=T!vu=T!vu=T!vu=T!vu:T!vuA!|~AV!|~&T!|~9T!|~6Rp+02Pp+02O!|~&N!|~1S!|~;X!|~PV!xl=W!xl=W!xl=W!xl=W!xl=W!xl=W!xl=W!xl=W!xl=W!xl=W!xl:W!xlC!sm1X!vX=X!vX=X!vX=X!vX=X!vX=X!vX=X!vX=X!vX=X!vX=X!vX:X!vX?!|DAZ!|D&X!|D9X!|D6Vp+02Tp+02S!|D&R!|D1W!|D;\!|DPZ!xO=[!xO=[!xO=[!xO=[!xO=[!xO=[!xO=[!xO=[!xO=[!xO:[!xOA!sk1\!v;=\!v;=\!v;=\!v;=\!v;=\!v;=\!v;=\!v;=\!v;:\!v;=!{bA^!{b&\!{b9\!{b6Zp+02Xp+02W!{b&V!{b1[!{b;`!{bP^!x2=_!x2=_!x2=_!x2=_!x2=_!x2=_!x2=_!x2=_!x2:_!x2?!si1`!uv=`!uv=`!uv=`!uv=`!uv=`!uv=`!uv=`!uv:`!uv;!{$Ab!{$&`!{$9`!{$6^p+02!zx$[!{$&Z!{$1_!{$;d!{$Pb!wm=c!wm=c!wm=c!wm=c!wm=c!wm=c!wm=c!wm:c!wm=!sg1d!uY=d!uY=d!uY=d!uY=d!uY=d!uY=d!uY:d!uY9!zFAf!zF&d!zF9d!zF6bp+02`p!~Z$!zF%^!zF1c!zF;h!zFPf!wP=g!wP=g!wP=g!wP=g!wP=g!wP=g!wP:g!wP;!se1h!u<=h!u<=h!u<=h!u<=h!u<=h!u<:h!u<7!ydAj!yd&h!yd9h!yd6fp+02dp!}Y$!yd%b!yd1g!yd;l!ydPj!w3=k!w3=k!w3=k!w3=k!w3=k!w3:k!w39!sc1l!tw=l!tw=l!tw=l!tw=l!tw:l!tw5!y&A!$KM%2!$KM82!$KM52!yZ%p!|X$!y&%!$KM02!$KM:30!y&Pn!vn=o!vn=o!vn=o!vn=o!vn:o!vn7!sa030!tZ<30!tZ<30!tZ<30!tZ930!tZ3!xH@3!$Gb%3!$Gb83!$Gb52n!xa$!x1$!xH&!$Gb02!$Gb:3!$GbO32!vQ=3!vQ=3!vQ=3!vQ:3!vQ5!s_14!t==4!t==4!t=:4!t=1!wfA!$DA%3!$DA83!$DA532!x#$!zV%!wf%!$DA03!$DA:3!$DAO36!v4=7!v4=7!v4:7!v43!s]18!sx=8!sx:8!sx/!w+A!$A>%3!$A>83!$A>536!wE$!vm$!w+%32!w+1!$AM:3!$AMO3:!uo=;!uo:;!uo1!s[1<!s[:<!s[,!vJA!$>@%3!$>@83!$>@53:!vc$!v3$!vJ&6!vJ1!$>=:3!$>=O3>!uR:?!uR,g01F:S4\g01F[S4]g01GdS4^!$j=$3>g01HkS4_!tK$g01J0S4`!$k2$JMS4aQ1Cp,1SQ!s0$!$}x+!s5&<p+03=!s6,6!s62r!s/%!$gJ$!s1%!wA%!s1':!s1,9!s1,8!sf&1T!s:,7!s1,6!sE&4Z!sN2Q1TQ38Q1CO1O3O3O3S4b!s/%!s$7g01JmS4c!s0$L5S4d!${D-4eg01MCS4fO4S4gO3S4hg01NHQ1ug01OQg01PCS4ig01QLS4jQ!%@N9!s%plO1S4kO1S4!s0$mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=g01RUS5!$<s+1S5?O2S5@Q!vK/!sT%AO1S5BO1S5CO1S5DO4S5EQ4aQ!zp$S^Q4jQ!tS%FQ2UQ2h!s7$!tU$GO4S5HQ38Q4]O1O3S5I!#Bd%Yg01TgS5JQ4gQ5@O2Q!s1&DO2O2eQ!{l,!s<$EO4eQ4\Q4]Q4hQ!sy,g01Ul!sP+!%/$,!{P$!s0+p+01QQ!$ty$!sE,!$vV'!s9%>O1f0O3!~-$>Q!${c&Q38Q39O1Q!${T%Q3<Q!${@%Q3>!$y'+@Q3A!s%$BQ3CQ!$y|%IQ3FO4Q3MO7Q3NQ3R!$xO$!$xC$!$x:$!t=$!$x2+f0f!&/w&;f0!th&?O1O!$}\$<!$w[$g01W7!u_/9Q2:Q3^Q2Ng01WWQ2hO1O2O2S5KO2g01X!sT/5K!uTGg01XZS5L!uY7g01Y>S5M!uu9!v4@!$}e$TO2S5Ng01YbS5O!vD,S5P!vtD5O!$}b&7O2S5Q!sa+RO7Q2`Q3AO1Q!tj:!t,Eg01ZIS5Sg01[0S5T!s<$LQ10Q1!$MX$!t<%O7O8!xAF!$w?%f0O2S5UQ1Sf0!u,&V!#;U%!sE$1O2S5WQ1Yf1!%}k,:!x2%O!%'a-!y'0p+02RO2!y0/O3O6O8Q1aQ3:!%qj$5XQ5X!#<h&?Q5X!xI$[S!|D&?!$@u$!}5$_p+03AQ4`Q1CQ!#9VG>!#9V1>!#9VB=!s1,;!s1,!#9a4!#9V/8!s1,7Q!#9,>Q4cO3Q4eQ4fO4S5YQ5FO2Q2UO2O1Q2hO4g01\TS5ZQ5Xf0O2!#=2%Cg01]6f0O1Q5JQ5YQ5GO2O3O2i2?2bs!x>$?!#4D5HO4eg01^3!#4F$O2O6O6g01^TS5[!sP/4aQ4]Q5EQ5IO3O4S5\eQ5\g01_!#5%$!s}'?Q5YO3!sU'H!s^,!#6@'O3S5]f0O4Q!t0+?!u$$]O4S5^eQ5^g01`kS5_!#?]/BQ4!y{$`!$<J<3BQ43O2S5aQ44O3S5b!sG66O2S5cQ47O3S5d!sG69O2S5eQ4<O3S5f!sG6=O2S5gQ4>O3S5h!sG6@O2S5iQ4BO3S5j!sG6DO2S5kQ4EO3S5l!sG6GO2S5mQ4HO3S5n!sG6JO2S5oQ4KO3S5p!sG6MO2S5qQ4NO3S5r!sG6PO2S5sQ4QO3S5t!sG6SO2S5uQ4TO3S5v!sG6VO2S5wQ4WO3S5x!sG6XO2S5yQ4[O3S5z!sG53iO2S5{!$N>$3<!#<N$|!sN6kO2S5}!$`~'3!$T&,!s[%~!s[6oO2S60!t'&;!sN$61!sN6rO2S62!t',:!t'26!y}63tO2S64!t'&:!sN%5!sN6vO2S66!sN&9!sN%7!sN6xO2S68!sN&8!sN%9Q36O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2fcQ5_Q5bQ6Lf_!s1$dQ6Kf[!s1$fQ6JfW!s1$hQ6IfS!s1$jQ6HfO!s1$lQ6GfK!s1$nQ6FfG!s1$pQ6EfC!s1$rQ6Df?!s1$tQ6Cf;!s1$vQ6Bf7!s1$xQ6Af3!s1$zQ6@f2!s1$|Q6?p+01@!s4$~Q6>f{Q5_Q61Q6=fw!s1$3Q6<fs!s1$5Q6;fo!s1$7Q6:fk!s1$9Q36fgQ1iO4!s$K!w`,5`Q3j!#9J+B!#9JN?!#9J1?!#9JB>!s1,!#L,,!#9U4!#9J/!#LA0!#9JK6MQ5F!$jF25a!ud&6MQ4jQ57O1S6N!sL4c!sL-i!sO$8O1Q5!zF$O!sT4e!sT05FQ5>Q4;O1O2S6P!sT4g!sT62S!sT%Q!sT4i!sT,5>Q4AO1S6R!sL4k!sz7|O1S6SO2S6T!sW4m!s}02!u}$U!sL4o!sL1WO1S6V!sL4q!sL03sO1S6W!sL4s!sL1nO1S6X!sL4u!sL01^O1S6Y!sL4w!sL1XO1S6Z!sL4y!xY02dQ5CO1S6[O1S6\!sT4{!y/1:O1S6]!sL4}!y/49!y/+^!sT360!sz1;O1S6_!sL42!uD-@!sD44!sD-=!sD46!t01BO1S6`!sL48!sj-D!sD&36O2!s$KS6aeQ6aeg01aFQ6M!#3/%ag01bOS6b!#Bv$boS6cO2S6dg01d8S6eQ1CQ6cQ1^Q5FO4Q4aQ6dQ!s=+42Q6N!s=65Q6O!s=68Q6P!s=527Q6Q!sT6?Q6R!s=6CQ6T!s=6FQ6U!s=6IQ6V!s=6LQ6W!s=6OQ6X!s=6RQ6Y!s=6UQ6Z!uE6:Q6\!s=6NQ6]!s=51XQ6^!s=53nQ6_!s=6qQ5@!s=6sQ5=!s=6uQ6`!s=6wQ5DO4Q38Q6dO1!#73<!s$3S6fO3S6geQ6gQ5_Q1DQ2=Q1Y!%W+1!s%~!s%OZ!$ez-!s$uS6hO1S6iO2S6j!#Pm%DQ2FQ1Y!#<X+!sE%kO2S6!#Ga$!&Q'+p+03@!#9%$m!sZ$!s8'!s[&nO2S6o!s[16!s[-p!s[$!s8'Q4?O2S6qO2S6r!s[1rO2S6s!sT$r!t&&tO2S6u!sM&3e!x1$!%KC&!v^+1Q11Q3p!uj1vO2S6wO2S6x!t4/!#>x$2S6yQ1Y!s3$Q!sQ%zO2S6{!sQ3=O2S6|!sQ&=!#TR$6}O2S6~!sQ3<O2S70!sQ&!&q%$S71O2S72!sQ3;O2S73!sQ&;!uC4!'$2,S74O2S75O2S76!vL01TO2S77!%[D%!t<%8O2S79!t<3:O2S7:!t<&:Q!sx%!tQ$<!sQ39O2S7=!sQ&9Q1^O2S7>O2S7?!tK04ZO2S7@Q1YQ4Z!wq%7AO2S7B!sM&!tg+!t<%CO2S7!s?%!tm0g01dXS7EQ1CQ2eQ4cQ1TO4S7FO2S7GQ1YQ7!$gw$2Q6h!v-%HO2S7IO2S7J!ta0!sk&!%hM$!sp,KO2S7L!sp$KQ!sc%MO2S7N!sc7f!s^,OO2S7P!s^$O!s^&QO2S7R!s^7g!s^,SO2S7T!s^$S!s^&UO2S7V!s^7h!s^,WO2S7X!s^$W!s^&YO2S7Z!s^7i!s^,!xf$\!s^$[!s^&]O2S7^!s^7j!s^,_O2S7`!s^$_!s^&aO2S7b!s^7k!s^,cO2S7d!s^$c!s^&eO2S7f!s^7l!s^,gO2S7h!s^$g!s^&!yL$j!s^64!t>-kO2S7l!s^$k!s^&mO2S7n!#O,$7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2Q5_Q2=Q6j!#d`$p-0Q!#g9@!#d^8!#bm<g01e4S88!sE7f3O6S89O7S8:!#c_+P!#bWBi2@4__p!%a4$@S8;!u+&1DQ5Uf!ui$<Q5W!#b3-!s+$@S8=f!%gu$!&^|;!%dr$PO!#9p28>O2!%_:$8?!%oq%2LO3!#bx-!v`y89!#fOA!%fP08>O2S8@O3Q5OQ!#f[-2AO1O3S8A!#gt&8BO7S8C!w>+!#hdCS!t1&6iO2S8D!sn+E!wvC!wn%!wk+f1!wI%f0Q!vt+O2S8F!#gE$6i!#g60!x%%f0Q2=!w?:O4Q5_Q6lQ87!{5$FQ6k!#lo%8;Q!xb$2H!#>_'p+02H!x$:!tr'!s%$4aQ39g01eXS8Gg01fDS8H!#I&$fmS8I!~w$gO2S8JQ!s?$Q!s:&!#7`$O2!s6'eO2S8KO3S8LO3S8Mg01gVS8NO2!y='O3Q!%mb+hBS8O!su$!s+$!%mn$!v@$Pf3g01h`S8Q!wo$O4f1Q!sR/!sX/!~O$Rf3Q!sS,!s2:O4!zZ[!~495O6S8S!zuK!%o8$7O2S8T!zu%!zb+!#oU-!tgg6O6S8U!tgH!td%_O2S8VQ!|^'!tgN!t2@5NQ5SQ8T!#v8&!sr'8EO8O8!#5UDA4__x!$&v$Ai2B4__x!#w|$B!|y%i2C4__p!sH%C!{>31Df3!}8'f1!}7+Q1Df5!s>&3!}P,S8WO!%w@%f3!s0$f3!}Z1!s+/!}f'A!s+$B!}r%!s+$C!}x$Q2!&r/%!&&3$!}I/!~7$p,4HPBLO8!~>6oQ86!s/$mQ6n!~>21S!#IC%B!&DC'2!s8-+02P!#7S=!~Q1Q8G!~-1jO2S8X!s:1iO2S8Y!s:1fO2S8ZQ!~D%[O3O3Q!~C$!s|3!sq2hO2S8\Q8M!sX,!~u+!~w,!~F6!s+&Rf4!~6-2!s2-!s>/!#3/<4O2S8]!sS/S8^!sb04!#32Mg01i>!{yU!},09O2S8_!},$S8`!}0$V!$#L'!slE8VQ8TO3S8a!sa$_!#3Tb!~&D!tn-S8b!sVA!tc&A!tc~!tc+_!vSH!w$&!#6sdU!$$hF!#5L'!#5N5!#?/GA!#5@$i2D4__x4!s4$D!#?I0!s%'!&|r$1\f2Q8>O2!#4n$!#57$f1O2f2!#5N%!#I&$!{o%c!sH&4f2!#5q-Q!s?,!#@D-Q1Df7Q1Sf3f4!s6%Yf4!#5u<!#5{<D!#@u'!#J^$!#4j'O2!#5}+!#68,!#51-D!#6>,+02PO9!#6<5rQ85!s/$pQ6q!#6<56!sw&Q27O2!s5,p+02U!#Ff~!#Ff,!$-^/!#EeK4?O2!yi'!#E_S!$,|$Yf!#Zk$!#EM7!wV&6!wV-!v;>!w4&uQ8!s/%sQ6t!#E5-!#9hB\!s/'ZQ8KO3O3S8dQ!#DY8!#7q&P!#8&2^!#Co/4!#Coe!$4`E3\O2Q5O!#7i&!'8@%2S8e!#43&8U!#3a\b!#CY:7O6S8f!t#\5P!t#;8O6S8g!#Cog!v1&4O2S8h!#8v'i!{QI!#7q$!#GU'8eO3S8j!{W+!#65R!#6,/B012Ci2E4__p!#Do$E!zd9!#5y$3\f1O2f4!#5g&f6!#6<-2O2S8kf8!#D\'5!#6l%T!#6M$5O2!#5lZ!#Do$!s+$Ef0Q8?Q2HQ3d!#5o,!#5k$!&3e%!#P5%1K!#E-4;!#4w7!uk:!}W6g01ibS8l!s1%jKQ1CQ2WO2S8mQ8XO3!}t'l!s+$mQ8YO3Q8d!#C`5!#C^8]!#CF/!#C:<6O2f6!sP-5!#O@q!zQG!{<%1!~G+n!#C%NnQ!&?^+!sf&oO3!#M,/!#34\g!#4vX!th%eg01k4S8pQ!#52'!xP%qQ8T!x7$!$B>'3_!#9q'!#3M:9O6S8r!#R%t:O6!#G1Jh!#S\~3Bf;O6Q8B!s|E!#5HJ8j!xu$D!#5:1!#5<Ti2F4__x5!s4$Fi2G4__x6!s4$G!#5X-!#5P$i2H4__p!#E#$H!~tB1DQ8kQ!']Z$!$\9,f3!#DC,D!#ES'3^Q2W!#DO%3_O2f8!sM':!sJ&7f6!#E&/<Q!#S},!#6Q&\f5!sM$!#E5A!#6MBF!s+$G!#6Y4!s+$H!#TV&Q3cQ3]!#6b3!&@m%!#tk$!#6p2J!#6u9?!#AY5xQ83Q5_Q3eQ6w!#Eg13g!&9a$,3Hmc!#`:<!we0!#7O+[!#6i1S8s!#Aj7!#RM+t!#^?p4!}SI3FQ8oO3S8u!{W$e!}VdS!#NY=!s@;f!}CBe!#5E,bO2S8v!tu+!ty0!#H~K6v!#63'S8w!~6P!}f0!}^=Df!|>'!&3f,f1!|j'4!#^$%Df6Q1Sf2!uN$!s$%Q1Yf2!tp$!|\@!|D93aQ3`Q3]Q3e!|51!|$,!#]n7{Q82!s/$yQ6z!#NX3p+03A!&K>%!s2%+030!{zC!#i?4!#K&,JQ8[!#?vC!|0$R!#?#[!#f~H8eQ!#>5'n!{ed!{K?!#>i<!{eAnQ5OQ!{Z;!tnRr!#XnG!~e6!|5%!#;GS!|=6i2I4__p!#;Y$I!yH<!#gI$!|Q$1!#C%-x!#I\$yO2!|R/!#XQ&!|W0Df9!|l$!#;Y&Yf3!|g7!#:K<!|s6!s+$I!#TB&!{t$O2!}-@!|=$!#:5+30!#Ix0!}8&~Q81!s/$|Q6}!}88!'tz$!s0$p+02o!#xH~!#xHK!$`x,1X!#XS+!#7:O!$aT'!#wkVf0!'x1'Yf!#\$$!#Y976y!vX;!wG%72Q80!s/$0Q71!wG3Yp!$TA$[!wG%>p+02n!wG~!wGP!#:t&1[!#:t,z!}r/z!vxVYf0!'{q'Yf1!ur%!#]3;!v4$!v;=!w&&6Q7~!s/$3Q75p+02!#{j&!~Q%!#AZ4!s+%!#A[$f2!#8f+!#QX,!#QZ$!#A~+{!w0C!vnA!#P`$]O2S8|!vy-^!#M|+!#Z'^!#BE%|!sr3!xRL74!xR-}!#77J!v~&!x6%^O2Q8y!#?M$74!#?M<!$|y$;p+03=!wr$p+02lO4!xF69Q7}!s/$7Q78g01kWS8~!t@$Sg01lE!s1+m:O3S90!$3U$91Q3Og01m_g01nEO2S92O4S93!sq$<Q7|!s/$:Q7;!#5g7<Q1`!z1%<p+02j!#5g~!#5gW`!#5g68}!#5=Z`!}C,!w~0!}C/70!v-;!wq&?Q7{!s/$=Q7>!}4<!|Sb!#B7$|!#B7'!$v_+!|K_!#sX%!|K45P!{nTQ8xf0O2Q8kQ8k!{gA=!{l'!%9y$m!{g1p+02i!vy&BQ7z!s/$@Q7A!z=y!w=A!#M8$XO2S94Q!$wX-Q89!#3sJ!w'$g01nk!{5&94O3S95!#=9XQ1SQ3Xf0!#Lj$!#ea%4Yf1!tu&6!{,:3Z!&fo%3Hsp!~6~!~6R!#]V6!s]@95!#\61!~XX!#Z2&YQ96!$9R<3Y!vR<!z_&DQ7y!#7M&CQ91Q92!#7g+xQ!#6w%JQ7w!s/$GQ7IQ!#7n&Q90Q7FO4!sZ,NQ7v!s/$LQ7M!sN1K!sN/RQ7u!s/$PQ7Q!sN1O!sN/VQ7t!s/$TQ7U!sN1S!sN/ZQ7s!s/$XQ7Y!sN1W!sN/^Q7r!s/$\Q7]!sN1[!sN/bQ7q!s/$`Q7a!sN1_!sN/fQ7p!s/$dQ7e!sN1c!sN/jQ7o!s/$hQ7i!sN1g!sN/nQ36!s/$lQ7m!sN1k!sN'!$lGN!s$,!$I<-g01oNS97!$lS%C!$lSN@!$lS1@!$lSB?!s1,!%#&,!$l^4Q!$lS-!%#>0!$lSK98Q53O2S99!|%&9!|%$O!$U6/Q97Q98Q54O2S9:!sO&:!sO>5O2S9!+Gw$Q9;!sO>6O2S9<!sO&<!#~@$!sO87O2S9=!sO&=!sx>8O2S9!+Do$Q9>!#]:$!sO89O2S9?!sO&?!sO>:O2S9@!sO&@!+2-6!sO&;O2S9A!sO&A!#Im'!sO5<O2S9!'4U%9B!#Ed$!sO8AO2S9C!sO&C!sx>BO2S9D!sO&D!sx>CO2S9E!sO&E!#H`$!sO76[O2S9F!sO&F!w7=2dQ6[O1S9GO2S9H!sW&H!tQ=2dQ9GO1S9IO2S9J!sW&J!uS=2dQ9IO1S9KO2S9L!sW&LQ7H!sW>KO1S9MO2S9N!sW&N!sWAMO1S9OO2S9P!sW&P!sWAOO1S9QO2S9R!sW&R!sWAQO1S9SO2S9T!sW&T!sWASO1S9UO2S9!$-Z$Q9V!sWAUO1S9WO2S9X!sW&X!sWAWO1S9YO2S9Z!sW&Z!sWAYO1S9!y1$\!sW&\!sWA!y1$]O2S9^!sW&^!sW'!$pON!s$,S9_eQ9_eg020SQ98Q4aQ6bg021]S9`Q1!{G$aQ6eQ!s4$Q53Q6iO4S9bQ4aQ!s@04!s@&c!s@45!s@&d!s@46Q4?O4S9e!s@47!sZ&f!s@48Q6vO4S9g!s@49!s@&h!s@4:Q27O4S9i!s@4;Q1[O4S9j!s@4<Q74O4S9k!s@4A!sZ&l!s@4B!sZ&m!s@4CQ1^O4S9n!s@36[!u`&o!s@39G!st&p!s@4I!tP&q!s@4KQ7HO4S9r!s@4M!s@&s!s@4O!s@&t!s@4Q!s@&u!s@4S!s@&v!s@4U!s@&w!s@4W!s@&x!s@4Y!s@&y!s@4[!s@&z!s@4]!s@&{Q38Q9aO1S9|!#=><!s$=S9}O2S9~eQ9~Q5_Q!#JB'1TQ!%Od,Q2ef0O4S:0!}0%:!#\x&S:1pB!'l`$D!sc=!$Wb$!sh%2!sh&2!sh+!%HF$3S:4!sk@f!sf%5!sf&5!sf+6!sf'7!$c{$:8O2Q1Cg022<S:9Q2yf0O2Q:1epB0123Q5_Q:4Q:8Q1CQ:9g023U!'A7%!sO%3!sO/!#T>&:9Q!'A^'!sM%6!sM'!#DB&!u52g0254S::!#Co%E!#CoNB!#Co1B!#CoBAQ!#Cz6!%1Z,!#D,%Q!#Co-!#D60!#CoK:;!x~%3S:!#BN%:!+d2&!x{9::Q:;!xu-3S:!#B^%:=!s_Gf!sZ%!#Bi%:>!sZ1!#8K&S:?eQ:?eg026!w;'D!w;OA!w;2A!w;C@!w0?!w#-!w;0!%5x0!w;KQ!~`22eQ1[!s=6!$r?%!sB8f!s=%!#30'2S:@eQ:@Q5_g027D!%FX%CQ:;Q6eg028MS:AQ1rg029TQ!%Vg$!$w412Q!$iF,:BO3S:CQ1uO4S:DO4S:E!#Mj%!x>%2VO!$MC%!wR$:BO2!%N8,!%6e$:FO2!#VQa!$lg,!#]VE!'Q52UO2!%Q#+!#UvN8<!u]&1\f1!sn%!#Uo8!$l\+N!#YAo!$k?K!uh1:BO2!$lJ2<!uyZ!+QI%f1!xK%:F!uy:!$k>+N!#Xh3!~]+!%S#$:;Q5FO2S:G!vr&!t1%Q:G!t2,O2eg02:[S:HQ:;Q:CO2eQ1rp-0g02;aQ!{,$Q:DO3g02<>!{P-g02=C!sF-S:IO4Q!sm&IO2n010!s#$20101eQ:EeQ1iO4g02=`!|@/4aQ6b!so%O2S:JQ:DQ38Q:JO1O3S:KO4S:LeQ:Lg02>jp,2fxQ1Fg02@7S:MQ5!#3r$rQ1uQ38Q1r!s]%N!s<$?Q6cO1Q5ZQ6cQ5G!$'%$!s<&!sN%OQ6fQ9}Q:Kp+03FQ!#5GGC!#5G1C!#5GBBQ!#5R6!#9g4!#5G/!#5f0!#5G=S:PQ4c!#5H$Q1h!%m|%DQ1kg02AEQ5>Q1lO1S:Q!w3$cQ4j!%$]%!s4+!$p4%!s9'6\!sB-g!sP0h!sK,T!s/'U!s/'V!s/']!sX'i!%Bk$g02BOQ6]!'ZY$2Q6S!$ea$6cQ5F!s['N!s/'O!s/'P!s/'_!s/'^!s/'!uB'6R!sn'@!s8'`!s8'G!tT'jQ4w!u</4x!s40y!s40z!s40{!s40|!s40}!v&,W!s/'X!s/'Y!s/'ZQ38!z0%3!s$aS:RQ38g02CXS:SO1Q9KQ!#:J$!#Mp'!#M_'!#MN'!#M='!#M+'!#Ls'!#Lb'!#LQ'!#L@'!#L/'!#Kv'!#Ke'!#KT'!#KC'!#K2'!#Jy'!#Jh'!#JW'!#JF'!#J5'!#I|'!#Ik'!#IZ'!#II'!#I8'9{!s/&!#=_-7H!#=_<!sB8f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=84!sT94!sT:m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!zY952!s=%!#QDX!s$cQ4aQ:AQ:CQ38Q:A!$?h$8!#=,%:AO2O1!s@'Q4aQ6b!s%'c!#[3$:TQ9`O2S:UQ6cO2S:VQ6eQ!s4$!s/$TQ9`Q6e!sV%!#G6$O4Q2hO4Q5GO4!t&$VO1O3O9S:WQ5]Q3O!#\@$D_S:XQ3:!%gv$2S:Y!sw$!s9+Q!sU$O4S:ZO2Q1qQ:Yg02EiQ1FQ!#>[$3PQ:NQ:Og02FkQ1h!#>-$g02H!#Q~$PO2Q:KO5Q!%i'&8Q:ZO3dQ3Qg02HXS:[Q1!%k4$16f1O!%b4'6f2O1f1f0O!%k]'2I6S:\f3f2O2Q:!$o?%O3S:]!#CR$!sN%Q:\!,8K$!s/%!%lG+6f3O1!sA$!&'=%S:^Q:]!sB&4O1!t$$!sB&g02I`f2!tO%f0n20!#BO&12!s-%0i2J2b!%#^$Ji2K2b!%6c$Ki2L1n!s1$LS:_Q!uW4:^pB112J!s+$K!s+$LS:`f0Q1<Q1jQ3jQ1hO1S:aQ3OQ1CQ1h!wC%!uR$!sK%!uT$Q1<Q:aO2O3dO4i2M1HpB212M!,C0$!u1$L!&/Y-g02JDS:b!#Q;%G!#Q;ND!#Br1D!#BrBC!s1,!#U[,!#B}4!#Br/!#Qe0!#UPLcg02KJQ:WO1S:d!yJ%DQ1p!vT$rQ!,>t$2LOg02MXQ6fg02NaO2Q:d!#I/$uO3S:e!%Wr%!&1Z'I!&1Z4!vd%OeS:f!#H3%EQ:cQ:WO4!&3W4G!#DY%E!&3W2!%Xy$!u+$Pj!u+&gO2O1g02QmS:hQ:c!s_$g02S5!sG&iO3!&40%!#VV$!yx$1O!&8O0!xK+H!xKOE!xK2E!xKCD!s1,B!xV?!xK0!#H^0!xKMjQ!xA0!wn5J!wn8Q!wi+FQ:j!wi:H!wi&F!wi:jQ!w_%Q:hQ:!sP&!wP:!&9S@I!t7&G!&9S8G!&9S5Ep+03!w&&!%p]$A!&9S0F!&9S:K!&9SD!yD1J!yDOG!yD2G!yDCF!yO8C!yZ4!yD0!yc1!yDMk!yDCL!yDBHQ:k!yD:!'H+%3H!yD:k!yD/k!ss&!yD3!w?0K!w?OH!w?2H!w?CG!s1,E!wJ?!w?0!~/1!w?MlQ:df1!w?6w!#=?$!wE&M!wEBIQ:l!wE:K!wE&I!wE11!wE'l!wE/l!ss&!wE1!}[AM!t/&K!}[9K!}[6I!w-$p!#3I$!}[$E!}[1J!}[;O!}[D!y<+M!y<OJ!y<2J!y<CI!yG8F!yR4!y<0!y[1!#gUK:df3!y986!y9-P!y9BL!v5&N!v5OK!v52K!v5CJ!s1,H!v@?!v50!|u1!|KMm!{Y:!'H+%3!'H+1!%qh&:m!{Y/!zc$L!{Y5!w347!w3-Q!w3BM!w3&O!w3OL!w32L!w3CK!s1,I!w>?!w30!za1!w3Mn!w3:O!w3&M!w315!w3'n!w3/n!sP%!w30!#3d@Q!t,&O!#3d8O!#3d5M!v:$p!#9q$\!v<%!#3d/N!#3d:Sf1O2S:o!#>D@!y,19!#ML$o!x|>P!x|&R!x|OO!x|2O!x|CN!s1,L!y:8J!x|6!yN1!x|Mp!x|:!'GO%3!'GO1!%{/&:p!x|/p!sP%!x|2!vW-Q!vW&S!vWOP!vW2P!vWCO!s1,M!vb?!vW0J!vb0!vWMq!vW:!+fq%3!+fq19!vW'q!vW/q!sP%!vW-!|SAU!t'&S!|S9S!|S6Q!v8$p!#6L$!|S$M!|S1R!|S;W!#=9D!xN'S!xN&U!xNOR!xN2R!xNCQ!xY8N!xd4!xN0!xm1!#=AL!xK8!'FM%3!'FM1<!xK&!u{%V!u{OS!u{2S!u{CR!s1,P!v-?!u{0!{u1!{KMr!zk/r!up%!zk0!v?3!+iZ%3!+iC$S:s!vB+=Q3j!#s0%t!sH,O3S:uf0!$1&&!su$!s[3!vw+W!vwOT!vw2T!vwCS!s1,Q!w&?!vw0!z;1!vwMvQ:Q!vw+v!v-%38Q:!&Jk%!v|:X!v|&V!z=1>Q!vq%!s=%!}h'ef0O1Q:uQ:_Q!#_F'mQ:t!#_>&l!#_>2m!#_>+t!#_>%!#_9$!~x'!,u|$lQ1ig02T9!s4%O2dO3Q:tO3Q3UQ1=Q:t!sS$!u33!'FS%3!'F<$S:w!u6+@!#4X$!'FU&i2N1b!y$$Nf1Q1mf0O6!su5Y!su&W!v&1?!#5a%!s=%O3g02T\!#6P=!+l9%3!+l983!+l953W!wu$p!~e%\p!#6v$!$|$':!wp%!#6S:!+l<?f@Q5_!{l'!v>-!t[&!'In1@p+03V!tV$!tS&!t[$!'In,S:y!u#$O6S:z!t^1wfB!#G,,!'Iz5S:{O2f0Q5_Q:zQ:{Q5_!+I[7f@O5S:!&MB/f@!&Mg$:}!&Je%T!$%E$~!sK3kO2S;0Q!&L_'!'C=,!sX$;1!sX3oO2S;2!s}&!|;$S;3!sK3rO2S;4Q3jQ:y!sI%5!sI3tO2S;6!tH%Q2}!%<f$!ty%2!tK'7!sX0xO2S;8Q3j!#3V%!'o-$;9O3S;:O2S;;O2S;<O2S;=O2S;>!%{x$!si-41O2S;?!&V49f@!&V1$;@!&V1$;A!sD36O2S;B!&V-$;C!sD39O2S;D!&V'$;E!sD3!ta$F!&V$$;G!sD3@O2S;H!&U}$;I!sD3DO2S;J!&Uz$;K!sD3GO2S;L!&Uw$;M!sD3JO2S;N!&Ut$;O!sD3MO2S;P!&Uq$;Q!sD3PO2S;R!&Un$;S!sD3SO2S;T!&Uk$;U!sD3VO2S;V!&Uh$;W!sA0XO2S;X!&Ub$;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2!#5C%!|N%Z!'pz$1!+`Q$=f0!xS-!#4x%{Q;?f8Q41Q3O!#k\$Q4!#:0$pQ3t!s/'xQ38Q1p!$'U$S;e!#^s$O6Q5_Q;AQ;d!tE33!tE144!t?+wQ;@f8Q43!t?-3Q!sy2CQ;c!sy36!sy27!sy+sQ;Bf8Q46!sy-6!sy3EQ;b!sy39!sy2<!sy+oQ;Df8Q49!sy-9!sy3GQ;a!sy3=!sy2>!sy+kQ;Ff8Q4=!sy-=!sy3IQ;`!sy3@!sy2B!sy+gQ;Hf8Q4@!sy-@!sy3KQ;_!sy3D!sy2E!sy+cQ;Jf8Q4D!sy-D!sy3MQ;^!sy3G!sy2H!sy+_Q;Lf8Q4G!sy-G!sy3OQ;]!sy3J!sy2K!sy+[Q;Nf8Q4J!sy-J!sy3QQ;\!sy3M!sy2N!sy+WQ;Pf8Q4M!sy-M!sy3SQ;[!sy3P!sy2Q!sy+SQ;Rf8Q4P!sy-P!sy3UQ;Z!sy3S!sy2T!sy+OQ;Tf8Q4S!sy-S!sy3WQ;Y!sy3V!sy2W!sy+KQ;Vf8Q4V!sy-V!sy/!sp2X!sp2[!sp+JQ;Xf8Q4X!sp-X!sp-!$nr=:|eQ5_Q:~Q;>!t?23i!#4q3+03U!#4r+p+01XQ:}f8Q3i!tI,3i!v631Q;=!t'3k!t'3!#>2%W!#>20!t8,TQ;0f8Q3k!t8-k!t833Q;<!t83o!u=7T!t'1PQ;2f8Q3o!t'-o!t'35Q;;!t'3r!u=4:x!t%1LQ;4f8Q3r!t%-r!t%37Q;:g02U6S;fQ1=Q;6!#LX/Z!#LXNW!#LX1W!#LXBV!s1,!#L9,!#Ln,R!#LX5!#M&0!#LXK;gg02UTS;hQ:RQ3!,,&$1!#BW%!+u@&^!tY%!$PC$2:O2S;!$me$2|O2O1S;jf<Q3tO!#<&$=Q;j!vg$!wK$Q;6Q;j!#KC'!t#6UQ!st-S;kO1S;l!zJ4!#D4/V!tu%!xE'g02VY!v/$!t/$3jQ;k!sY3UO2O2S;m!tq$CQ1=!#Gs$Q3j!$RX&!s=$!$Oh4!%VQ,!$OFF!%Uf'pQ!%S{%!&|F-!-%u&!wQ&3JO3Q!+}%+K!s\'qQ8e!sI$!%-7%!%1KM!+zA%!%S:$3^f1!v|/Q1\Q3S!%]\%1!vc$3pB!%1b2Wp,1SO!&|Z08!x<'l!v}$mO1O3eQ1wfA!yK$f0O6i2O1A!sU$OQ!|D&!#bm&;gQ!yw&x!yw&;9f<Q3x!yI,9!yI$;:!y>,!|<%X!#I>$n!y#2!sC%Y!vj%!xt%!sp'nO2!t{'nQ;n!tv,x!tv%!tq%!#6t0ze!#N=$f:f1g02W6f1Q;eQ1tQ3Qf0O5O2i2P2Hr!t8$P!s+$0!sb%i2Q3Hms!s{$Q!#T=$i2R4__rc!s4$!-HL$Qi2S4Hinv!s4$Sf1f0O2n211100001012!s/$0!#Y`$Mi2T3Hf!t<%T!sSEU2H!t5%U!sRC!s+$1!sL'0!sL-123000i2V1e!u-$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpin!uy%Zi2[4Hsc0!s4$[i2\3Hs!v$%\i2]2K!#SQ$]i2^3K3!$9J$^!t^+0!uX;_3K3!s3%_!u37!sS1`3K29!s3$`!sSEa3K28!s3$a!sSEb2K!,4r$b!sREc2K!%hp$c!sREd2K!%Tw$d!x[Ee3K1!tS%e!sSEf3K1!tT%f!sSEg3K1!|Z%g!sSEh3K1!x:%h!uVEi3K1!xZ%i!sSEj3K1!s3%j!sS=i2k3P2!sz%ki2l3P2!sZ%l!ycEm3P1!y6%m!t\En2P!sR%n!sREo3P1!yb%o!sSEp3P1!%na$p!sSEq3P1!y8%q!sSEr2P!tT%r!sREs2HK!s2$s!w2?t4Hmc'!}|$ti2u4Htt!s4%ui2v4Hsp!s4%vi2w3BLd!s3$w!#5c$!s2%i2x3BL!~f%xi2y3TDl!s3$y!sR-x!s8%i2z3Cp!#b@$zi2{5C594!u#%{!xKE|5C593!{Z%|!uvE}3C!|/&}!sSE~3C!tW&~!sS?2124i303_H!|/$30i312MP!s2$1!t4D322MS!sR$2!sRE33_H!{k$33!sSE43_H!s3$34!sSE52_H!sR$5!sRE63Har!sS$6!sSC!s+$\!sL'1!v\:!tG%i373HD!u$%7!tTE84HPB'!sT$8!sTE93HS!sS%9!{`>3:3HL!{C$3:i3;3Hpd!sZ$;i3<3Hb!zc$3<!zTD3=3Hbv!sS$=!sS=i3>4HBI!t=%>i3?5Plens!s]$?i3@4Plen!s4$@!t@EA3Pdl!sS$A!sSEB3Pfc!sS$B!sSEC5Pb!#@X%3C!uD?D3HP!uC%Di3E3Hmx!sZ$Ei3F3Hm!u@%Fi3G3Hkm!s3$Gi3H2Hk!s2$Hi3I3Hn!u9%Ii3J2H!tp%Ji3K2H!sd%Ki3L2HD!s2$Li3M3HAG!s3$Mi3N3HPu!s3$N!uJEO2HB!sR$O!zY+!sR<P2!u2&Pi3Q2!uK&Qi3R1!u0%Ri3S2!u/&Si3T1!u-%Ti3U2p!s=%U!sr$Li3V1!xM%Vi3W1!u{%Wi3X2m!{\%Xi3Y4reg!sK%Yo").
Qed.

(* [comment removed for export] *)
Lemma repi : forall regs m0 m s n c nl j,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 1 <= j < 10 ->
  sb_room PBL s (BL c) ->
  let s' := send_bits s (BC c) (BL c) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x12c)) : word) m s6p_rom)
           (mkst R (if j - 1 =? 0 then ((waddr! (AddrP.f_send_tree + 0x15c)) : word) else ((waddr! (AddrP.f_send_tree + 0x12c)) : word)) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m' s'
    /\ (RREGS R n c nl (j - 1) s'
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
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
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  sbs_ok PBL s (repeat (BC c, BL c) jn) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x12c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0x15c)) : word) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m' (sbs_run s (repeat (BC c, BL c) jn))
    /\ RREGS R n c nl 0 (sbs_run s (repeat (BC c, BL c) jn))
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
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
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6_2p ()) [] "#,8kp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8O1O1O1pB1!ta%5OS1?Q!s%'g003ng00EOf6f4f3f2f1f0O6g007:S1@g00?1S1Ag00?MS1Bf5O2S1CQ1Af5p,2mcO2O2Q1@Q!s:&g009_S1DQ11!s%'!u2&EO1S1FO1S1G!sZ,g00?kS1Hf5Q1D!uo7!s%/:!u@%!s$1S1IO1S1J!tV/!su-!v|$KO1S1L!sH+AQ1Bg00VVS1Mf5O1O2!s:$!s2$!s^$9O1S1N!sV&g01CHS1Op,1Sp,2spp,1t!uq$f<O5!sG$0FhS1P!wB%JZS1Qf<g00CDS1RQ1!tY%!w{$Sg00CgS1TO3S1UO2g01DXS1Vf9O1O3!tj$PQ1<Q1Qf<Q!sb&GQ!sU%WO2Q1Vg00@GS1Xf:!s|$3O1O2!sb=!uy%!w?$YO1S1Z!sr&[!sr$f8!s`C1Q!z0%\O1S1]O1S1^!sh&_!sh%7!sh@!s]$`!sX&a!sX$Q1XQ1Xp,1S!x^-1!s%-!s5%K!xV7bO2S1cg01BkS1d!sf$!tl$ef9O2!u}'!u@:!xp$fO1S1g!t^&h!t^&Mf6!t/$3!sj$!s$$g00@dS1iQ1=!s%$@g00A>S1jg008WS1kg00BBS1lp,2fxf>!t9$;!uG72!s+'2!sA-2Q!tX%mO1S1n!uX/o!ui3p!t{&qf=g00DCS1rO5Q!tG'0g02XBS1sf:O1f=Q1rO5!wU$g02YPS1t!zq60f<f;f:O8!~}$5O1S1uQ1Pg00GBS1vg00GbS1wf0g00HjS1x!v,$J:S1yO3S1z!w$,2f1O2S1{Q1Qf@f1O2O3!#3j$i201rpB1120O2O2i211RpB0121O2f5Q!|X8>!|X$!t',?Q1U!yy%<!yy4?Q!{s&Q1Xf=!{n>?Q!{P';!sB7!{&&:!sB7!zl-cQ1dQ1ef<!y{5?Q!y]-9!y]3!sz0@!uG$S1|Q1Vf=!tA4@!uJ$S1}!uM&>!uM>@!uM$S1~!v=9@!uP$S20!uo9@!uS8=!uS5@!uS/:!uS1Q!|'-Q1jQ1k!zS+BQ1qfAQ!zg1Q1sf>O1!s>&!t`&!z]9@f?f>O8Q1uQ!z+,!y{$D!y{/!yv,!yq+0!u2,B!yU+?!uw4C!yU/A!w->C!yU+!sk8!yU&>!sB7!w$6@!w$5C!w$/=!w$3!sx-D!u%/B!u%>D!u%+@!sB7_!uE;D!u%8A!u%5D!u%/>!u%/!y%>FQ1qfE!y%6BO1!s>&!y%@DfCfB!y%8H!y%MF!vb/D!vb>G!vb+C!sB7!vb&B!sB7!vb6D!vb5G!vb/A!vb1!sv-H!tV+D!t:4H!tV+C!sB7!tV6E!tV5H!tV/B!tV,!x8>JQ1qfI!x86FO1!s>&!x8@HfGfF!x88L!x8MJ!v7+F!us4K!v7+!sB8!v76H!v75K!v7/E!v7/!st-L!t8+G!t84L!t88I!t85L!t8/F!t8'!wG>NQ1qfM!wG6JO1!s>&!wG@LfKfJ!wG8P!wGMN!uq+I!uq4O!uq8L!uq5O!uq/I!uq,!sr-P!sr8M!sr5P!sr/J!sr%!vc>RQ1qfQ!vc6NO1!s>&!vc@PfOfN!vc8T!vcMR!uS8O!uS5S!uS/M!uS'!vE-T!#Fi&L!#D\$21!sU$p,1S!sR=!#N_$4O1S22O1S23!sb&4!tb'p,1Sg00mUS25p,1tO1O2S26O1S27!s{>!#Fd'!#O\$28O1S29O1S2:!t0&;!t0,2mc!#7/+S2<O1S2=!u$@!sv%>O1S2?!sv&@!u$/!uO'!s%5FO1S2AO1S2B!#H0,2CO1S2DO!uz$E!tI;N!t9&F!t94!#IQ1!#Ic'1Q22!t/%G!t:,H!s1,IO2S2JO1S2K!whA!uf$LO1S2M!tS&N!tS&!u_42C!uO,O1S2OO1S2P!t,>!xl$Q!s}&R!s}&cO1S2S!s\=!wH%T!s\&!#BD$Q1NO1S2V!t:>EO1S2W!s\&X!s\&eO1S2Y!ydAY!uC%!#Qq%2!#8H$Q1`O1S2\!vZA!sa&]!sa&^!sa&ZO1S2_!tDAF!sa%!#Qs%2!}`'!wO$b!v;>!yw$c!s\&d!s\&GO1S2e!~2/!t<2!|:&f!s^&g!s^$g01E]S2hp,2sp!sP'm!sP%iO2S2jO1S2k!#K8-!s$1!#5X=VQ1qfU!#5X5RO1!s>&!#5X?TfSfR!#5X7X!#5XAE!u{,VQ!#4X>WQ24O2Q!#3s3WQ2;O2Q!#3-3WQ!~h$!}{4WQ!}m$!|v4WQ!|X$!|/4WQ!{q$!{i4WQ!{S$!{K4WQ!{5$!{,4WQ!zj$!zb4WQ!zG$!z?4WQ!y|$!yt4WQ!y^$!yV1WQ!y;$!xlA!sk-X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk:X!vk7X!vkC!|W>ZQ1qfY!|W6VO1!s>&!tQ&!|W9XfWfV!|W8\!#?1LZ!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL:[!xL7[!xLE!si-\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ:\!vQ7\!vQA!{u>^Q1qf]!{u6ZO1!s>&!tO&!{u9\f[fZ!{u8`!{uM^!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x2:_!x27_!x2C!sg-`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v7:`!v77`!v7?!{A>bQ1qfa!{A6^O1!s>&!tM&!{A9`f_f^!{A8d!{AMb!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp:c!wp7c!wpA!se-d!uu:d!uu:d!uu:d!uu:d!uu:d!uu:d!uu:d!uu:d!uu7d!uu=!ze>fQ1qfe!ze6bO1!s>&!tK&!ze9dfcfb!ze8h!zeMf!wV:g!wV:g!wV:g!wV:g!wV:g!wV:g!wV:g!wV:g!wV7g!wV?!sc-h!u[:h!u[:h!u[:h!u[:h!u[:h!u[:h!u[:h!u[7h!u[;!z1>jQ1qfi!z16fO1!s>&O!z1?hfgff!z18l!z1Mj!w<:k!w<:k!w<:k!w<:k!w<:k!w<:k!w<:k!w<7k!w<=!sa-l!uA:l!uA:l!uA:l!uA:l!uA:l!uA:l!uA7l!uA9!yU>nQ1qfm!yU6jO1!s>&!yU@lfkfj!yU8p!yUMn!vz:o!vz:o!vz:o!vz:o!vz:o!vz:o!vz7o!vz;!s_-p!u#:p!u#:p!u#:p!u#:p!u#:p!u#7p!u#7!xy>rQ1qfq!xy6nO1!s>&!xy@pfofn!xy8t!xyMr!v`:s!v`:s!v`:s!v`:s!v`:s!v`7s!v`9!s]-t!te:t!te:t!te:t!te:t!te7t!te5!xE>vQ1qfu!xE6rO1!s>&!xE@tfsfr!xE8x!xEMv!vF:w!vF:w!vF:w!vF:w!vF7w!vF7!s[-x!tK:x!tK:x!tK:x!tK7x!tK3!wi>zQ1qfy!wi6vO1!s>&!wi@xfwfv!wi8|!wiMz!v+:{!v+:{!v+:{!v+7{!v+5!sY-|!t1:|!t1:|!t17|!t11!w5>~Q1qf}!w56zO1!s>&!w5@|f{fz!w57p+01A!w8M~!um9p+01@!up9!sA&!us4!s>&!uv1!s]1A!sx=A!sx:A!sx/!vn=p+01CQ1qp+01B!vt6~O1!sA,!vw?!tB$!uA$f~!v};E!v}L!te%!uk<D!uk:D!uk1!s[1E!s[:E!s[,!vFAG!vF&F!vF5!t~$!vI%F!vIHE!t}$!s]%!vL:I!vLPG!uT:H!uT,p,3HLbg00[Gp,1F!ti%1pp,3PBLO4!u#$!$Nb%p,1SO2S2l!s5$!$$`&\JO2S2mg00YNS2nQ2fQ1DQ2BO1S2oO2S2pO2O2S2q!sq/g00]SS2rp,1p!$OW'XQ!s7'!tL&2S2sQ!sf%!$Il$^aQ1AQ2mQ!s`12s!ti%!sM'_;S2tp,1F!$#A-m!sT%!#Eh%!sF&2JQ2f!s80!$L|5!$#O+O2Q1eO3!sd+!t}1!#?9,S2u!yMAL!yM&K!yM9H!yM%K!yMHJ!y/$!s]%!yM:N!yMD2qQ2up,3Hsp!wl&2i!t;$O2S2vQ1A!#{~$2!s6$wO2p,3Htt!x?'!$-$-2Q2>!$%n-xQ!$-p-y!sY'X!s=+!$0z$g00nhS2z!sQ'O2!$+@0!$O$0!$+=$!s$1S2{O2S2|!tc-3O1Q!sy,S2}!uO$!s7&!$$f&!$P0,2L!sw1~!x;$30O2S31!uk%mc!{w-2mcO2S32Q1HQ2<!t9/33O2g02Z`p+01MQ1B!s5$[BS34!wc$?!s>+3g02[eS35!sP,O2Q!s5%N!s5$Q1vQ!s]/O!s]$!ywAV!yw&!$#|4vQ1<f2!$S'3!$S-1!s;/n!w25!v?&36!$&B$37!$S{6!s/+!$SO238!s]&9n010!s#$20000!u#,!{ZCTp+01Sp+01R!{Z;!$%qB1!vo,P!vo$S3:g01F:S3;g01F[S3<g01GdS3=Q1k!tD$g01HkS3>!tw$g01J0S3!$`E$1JMS3@Q1?p,1SQ!s0$Q1B!s/4M!x-$O1!s6&26!s/%!uP$!s1&+0!sg'!uU$!s1,Q!s}=!s/42j!s^,P!sC+g014dS3AQ1?O1O3S3BO3!s$?g01JmS3C!s0$L5S3Dp,2ds!{K$2S3Eg01MCS3FO4S3GO3S3Hg01NHS3Ig01?CS3Jg02\BS3Kg01QLS3Lg00i7S3MQ!s%~!s%<g00iVS3N!zB%OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vg01RUS3wQ1BO1O4S3xQ3AQ3<O1!#>H%?g01TgS3yQ3GQ3vO2Q!s1&!sY&2O3S3zeQ!{I,!sD$xO4eg01^3Q3<Q3HO2S3{O6g01^TS3|!sQ0@!sI$!tF+O3S3}O4S3~eQ3~g01_\S40!sJ$!t1'UQ!|O%VQ!|J$Q!|EKP!|ECT!s1,!|P5!|ETQQ!|,CQ3CO3Q3EQ!{h$41O3S42Q3}f0O4Q!vE+UQ41Q!v2$43eQ43g01`kS44!#Bp/WQ21O2S45!$6~9!sJ&4O2S46Q27O3S47!sG6;O2S48Q2=O3S49!sG6@O2S4:Q2EO3S4;!sG6FO2S4<Q2KO3S4=!sG6NO2S4>Q2PO3S4?!sG6RO2S4@Q2SO3S4A!sG6UO2S4BQ2VO3S4C!sG6XO2S4DQ2YO3S4E!sG6[O2S4FQ2\O3S4G!sG6^O2S4HQ2_O3S4I!sG6aO2S4JQ2bO3S4K!sG6dO2S4LQ2eO3S4M!sG6gO2S4NQ2kO3S4O!sG51!u]$PQ1Vp+01T!|%$4Q!sN6WO2S4R!$FH%!#;H$!$X\-S4S!s[6!ux$T!t'&!yE$S4U!sN6_O2S4V!sN&R!sN%W!sN6!v-$X!$Ln-!u+$Q!#IH$2fO2S4YO2O2S4Z!sl%[!sl6hO2S4\!$M3$p+01QO1!sS%]g013dS4!w^$!tb$`O2S4!tD$bO2S4cO2S4!w:$eO2S4!t>$!w$$!sy$iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2foQ44Q47Q4pfk!s1$9Q4ofg!s1$;Q4nfc!s1$=Q4mf_!s1$?Q4lf[!s1$AQ4kfW!s1$CQ4jfS!s1$EQ4ifO!s1$GQ4hfK!s1$IQ4gfG!s1$KQ4ffC!s1$MQ4ef?!s1$OQ4df>!s1$QQ4cp+01D!s4$SQ4bp+01@!s4$UQ4af{!s1$WQ4`fw!s1$[Q4_g01@nS4q!v}$!$QK/!yd%!wP$rO1!sF$PQ1<f0!x'3UQ!wx%O1O3i221bpB0122g02VYQ1?!t$'VQ4rQ4Zg01>iS4s!s@%!#Al$Q1VO2g013<!xs$oO2Q1HQ1B!x~$!#G&$!s<0pO2!#BM'!se$A!sS'S4tQ4^g014@!sq%f1O3pB0000i232Ha!tj$3Q!sM$!s^'!su/123Q1Ti247__sat81pB2124i25!s7&2!s7$5S4u!sh$!#9P$Ag015DS4vO1g0160S4wQ!s3&hBS4x!#;g$6PS4yQ1?f!vs$zf!sE$`S4{!#A^$4S4|g016nS4}!s8$g017LS4~g0180S50!s;'8[S51g019:S52Q52g019ZS53g01::S54!t<%:eS55Q1?Q!s+$g01;HS56!u$$3O2S57g01;kS58!s9$bO2O3S59g01k4S5:!s_$!sA%eO2S5;Q!sb&!$K~%2S5<!#CA%<NS5=!t4%Q59Q!sb&<g01[0S5>!sp,!wg$5?!%$z&3!}k%!s$$4g01=5S5@O7g01=UQ!ud&Q5!tz$Ag01>7f0f2Q4sQ1vQ3JO2S5B!zQ$vg01?cf0f2O2Q3JO3dg01@O!#<_$f1O3O4S5Ci264__ff!x,$6i278__varmap!s8$7i285__wit!s5$8i294__x1!yF$9i2:4__x!#IK$:!xd&1P!s+$XQ1Xf0!v`$S5D!$Zo%!#Pg%XQ!s8$f1!|1'3!yy$9!s+$:!#K%$!#<v$2i2;7__arith!tP$;i2<;liafast_de!tt%!}:%?!|X%O3eO8Q4XfsO6!~-$]Q4^frQ1TO4!s$I!#6X+45Q1VQ3y!#Ai%W!#AiQQ!#AiBU!#At>!#AiSR!#AiQ5EQ3LQ3mO1S5F!$lj246!uq&!sL&qO1S5G!sL48!sL+g01PCS5H!sT$rO1Q3w!#<8'1S5IO2S5J!sf4:!t4,5HQ5FQ3wQ2D!|X%K!sT4<!sT7I!sT%L!sT4>!u8-wQ2OO1S5M!sL4@!sz61b!sz%N!sT4B!sz01NO1S5O!sL4D!sL1eO1S5P!sL4F!sL1`O1S5Q!sL4H!sL1ZO1S5R!sL4J!sL1LO1S5S!sL4L!sL1GO1S5T!sL4N!xh1!#O-1uO1S5UO1S5VO1S5WO1S5XO1S5YO1S5Z!st4P!st1tO1S5[!sL4R!wL03LQ3sO1Q!yL%\!sT4T!sz-v!sD4V!u63!ti%]O1S5^!sT4X!xn1Ng02BOQ5[Q2fO2O2S5_!sY4\!t/1pO1S5`!sL&4^!#bf+!s$AS5aeQ5aeg01aFQ5E!#3h%@g01bOS5b!#:=$boS5cO2S5dg01d8S5eQ1?Q5cQ1LQ5FO4Q3@Q5dQ!s=+23Q5G!s=6:Q5J!s=6?Q5K!s=51NQ5L!sT6MQ5M!s=6QQ5N!s=6TQ5O!s=6WQ5P!s=6ZQ5Q!s=6]Q5R!s=6`Q5S!s=6cQ5T!s=6fQ5Z!u\6SQ5[!s=6GQ5\!s=6ZQ3v!s=6^Q5^!s=6`Q5_!s=6gQ5`O4Q3AQ5dO1!#7T@!s$,S5fO3S5geS5hQ5gQ44Q1@Q2lQ1Hp!$kC6!s%~!s%IIO1!s$~1S5iO1S5jO2S5kO2S5l!}T$!#g?%Q1BO2S5m!#G>%!sM%nO2S5oQ1@Q!s+%!sS,Mp!#NZ%2S5p!sZ$!s8'Q2MO2S5qO2S5r!s[026O2S5sQ1HQ26!t0&tO2S5u!sM&32!wb$!$r2&!v7+!#f`$]!uC1vO2S5wO2S5x!t4/p+01VO2S5yQ1H!s3$Q!sQ%zO2S5{!sQ3UO2S5|!sQ&UQ1NO2S5}O2S5~!sQ3TO2S60!sQ&TQ1JO2S61O2S6!#wI$@Q!v\+!u4229!u/-63O2S64O2S65!s^4!sz$6O2S67Q1@Q!sH6LO2S68O2S69!to/Q2jO2S6:!v{$j!v{%6;O2S6<!u>3SO2S6=!u>&SQ!t^%>O2S6?!tB$7!sW/g01dXS6@Q1?Q3NQ3CQ1BO4S6AO2S6BQ1HQ6!#pZ&5i!uV%CO2S6DO2S6E!tp0!sk&MQ3NO1!sp,FO2S6G!sp$FQ!sc%HO2S6I!sc7O!s^,!vI$K!s^$J!s^&!v:$M!s^7P!s^,NO2S6O!s^$N!s^&PO2S6Q!s^7Q!s^,RO2S6S!s^$R!s^&!y$$U!s^7R!s^,VO2S6W!s^$V!s^&XO2S6Y!s^7S!s^,ZO2S6[!s^$Z!s^&\O2S6]!s^7T!s^,^O2S6_!s^$^!s^&`O2S6a!s^7U!s^,bO2S6c!s^$b!s^&dO2S6e!s^7V!s^,fO2S6g!s^$f!s^&hO2S6iQ4!tY$!zH$kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73Q44Q2lQ5kQ4uQ4^p-0!u1$AQ4vO1Q!#S\%Q!#SL$!s]$4Q!#S3+XZS75!#PH+1Q52!s%$3g01Y>S76!sB7Q4~!s=854Q1!#Ra'BO2S77g01YbS78Q57O4Q5@O7S79g01e4S7:!sk7f3O6S7;O7g00fJS7<Q52O1Q79O8Q5AQ5C!#QC$!#Q7$!#Q-$!#P~&=4__p!#Q4$=S7=!v#&!xA'f0O2f!$$^&B!v$%>!#Wj,!#Po$=S7?f!#Xl$!%$I;!#5B$GO!#9n27@O2!#|t$7Ap,1Sf=O3!#QN$!#Q?%!wf?!w\,Q!wW9Q!wR:7;!wUB!#Vc$7!w^&7@O2O3Q78Q!#Ve%?Q10Q2BO1O3S7B!wk+CO7Q!wC'!t-A7g01ZIS7D!t0&5jO2S7E!sp&!w}C!wu%!wr+f1!wB%f0Q!vm+O2Q1Hf1!t#$!ww5f0Q2l!w57O4S7FQ44Q5oQ72!s/$mQ5ng01kWS7G!t>$Ag01lE!s1+m:O3S7H!~P%7IQ4sg01m_g01nEO2S7JO4S7K!sz'1Q!s2&rQ70!s/$pQ5q!xT%Q7=Q!y`+M!#<E$1Q1NO2!s5,p+01N!y9~!y9M7!x~$!}n%NO2S7L!x+'!xsLQ!xn+2MO2!xk^f0Q!%[W&Hf!#BD$!xc8!#7N$!vk+!vwBO4S7M!wj$uQ6~!s/$sQ5t!w6+!tR'?Q3@Q4vg01eXS7Ng01fDS7O!#N,$fmS7P!sJ$OO2S7QQ!s?$Q!s:&!#>/$O2!s6'!vg$RO3S7SO3S7Tg01gVS7UO2!xH'O3S7V!#7H+|!xMZ!#74E2xO2!xR$<!~?+WQ!#7#94O6S7X!xh-!z'R9!t#;5O6S7Y!yiK7!zS%!#4l'<O3S7Z!u5+[O8!ytH:!yz%i2>4__p!#bl$>!x_0!#8o$2xf1O2f!$Bk%7>f4!#je'1Xf2f3O2!#j`0!#bt-!zS%!s+$>f0Q7AQ31!$5Z'p,1Sf:f=O6!~H8!tZ1!zA,Q7NQ!z7'ibS7\!s1%jK!sK$eO2S7]!z%'QO2S7^O3S7_!zR'\!s+$!sH+PO2S7`O3Q7TO3O3Q!zE1!zB,xQ1?!s+'yQ1?f4O2S7af2Q!#k9+7bf!#?6&3O2S7cO4!zxw!xo&!#ja$!%@u%2S7d!xq&!#;<F7d!#5+&!%A1'7eO3Q7D!s~'7O2S7f!#5D'S7g!{][!{Z96O6S7h!}pY!{a%<!#m4&;Q7f!x&%!#7R&2{!#6h'S7i!tQ;7O6S7j!#7r/!uQh8O6S7kQ!#>hL7ZQ7DQ!#>X'S7lO8!}|Ki2?4__x3!s4$?i2@4__x4!s4$@!#9<%!~8$i2A4__p!sN%A!|m9!#D@'2O2S7!#Q$$Xf2!y;,!{=%n!~i$f5!sV'!sI$dQ1ef4O2O2!wD$f6!#:H$@f8!sJ+!#@F0Q1Xf3f4O2!#@M0!#3M<?!s+$@!#3Y-!s+$Af0Q2lQ30Q2y!$?t'!#VC$!#3p/9f:f=O:!#;C0Q44Q5xQ6}Q44Q32Q5w!#@5133!sq$!$A<$!#<%0S7o!#4[1!vo,!#:]f7X!#F?I!}q+!#:c+p!{;]Y!s@<!}e<7j!txB<!}R-~O2S7q!tx+rO7!#B,X5v!~C-s!#;<P!#;4%!{r$i2B4__p!|B%B!x:61@f!zo'0!{r-!#w=%@f4!{t'f6Q1Af2!uY$!s$%Q1Hf2!tx$!#;hF!{5%!s+$Bf0Q2}Q2|Q2yQ32!{>1f9f:O8!{/6{Q6|!s/$yQ5z!#H>3p+0!%RP%O2!s2%+01R!{:3t!{:5!#3-/!#<r0Q7`Q7T!#;~Czf1Q!#;U]7Y!#8`I!{p'!#;S'S7u!{p]!{V?!s@;k!#89AdQ78Q!{e-v!{e2!#9xg9O6S7w!#LJG!#39+x!tT/s!#9xL!#9p$!|f5!|^%i2C4__p5!s4$C!yl<1@f3!|r&1!|r-2O2S7y!#9f+f6Q1@f7Q1Af3!#3P%z!|x'@f9!}5$!#Eh$Q1Hf3!}07!#9Q<!}<6!s+$C!#Mk&!|C$O2S7{!}R=!sJ$f9f:!|k%;!}\6~Q6{!s/$|Q5}!}\8WQ1G!}Z%Wp+01Q!#Rj~!#RjWG!#R$+!#7`O!#SF+!#R_YG!#R_+1N!#R_>!v[$!vb=!wQ%62Q6z!s/$0Q61!wQ3!#mT%1JO2S7|!s3$p+01P!wT~!wTP!#;O&1J!#;O,}!}|/}!w,VHf0Q!&49&!w,$J!w,:5y!v1;!v{&5Q6y!#\L%64Q7IQ!#[m$~!sC$7Q6x!sC'6!sC+80!s`'wQ!sO&9Q6v!sO'8!sO'!s@$<Q6u!s/$:Q6;!wMy!#V@FiO2S81Q!#fI-Q7;!#T|Og01nk!xE&81O3S8!#[oYQ1AQ2i!#fP0Q2hf1!tu&3!#a_:w!$\_%3Hsp!#3t~!#3tP!#eM'!vlK82!#M`/!#3lY!#Kj+83!#e3=v!vR<!z_&?Q6t!s/$=Q6>!#3d7UQ1L!#4S$Up+01O!#3a~!#3aWL!#87Y!se%63!#cx^Hf0Q!&A%&Hf1!st$!#488|!v`;!wO&7Q6sQ!#3b%EQ6r!s/$BQ6DQ!#ie&Q7HQ6AO4!#3d+IQ6q!s/$GQ6H!sN1F!sN/MQ6p!s/$KQ6L!sN1J!sN/QQ6o!s/$OQ6P!sN1N!sN/UQ6n!s/$SQ6T!sN1R!sN/YQ6m!s/$WQ6X!sN1V!sN/]Q6l!s/$[Q6\!sN1Z!sN/aQ6k!s/$_Q6`!sN1^!sN/eQ6j!s/$cQ6d!sN1b!sN/iQ4^!s/$gQ6h!sN1f!sN'!$DLJS8!s72!#z1-g01oNS85!$D]%X!$D]QR!$D]BVQ!$Dh=Q!$D]RS!$D]Q86Q3mO2S87!#4@%7Q5j!#Fo%!#}++85Q86Q3nO2S88!sO&8!sO>oO2S89!sO&9!sO>pO2S8:!sO&:!#o%$!sO8qO2S8;!sO&;!sx>rO2S8<!sO&<!#Tt$!sO8sO2S8=!sO&=!sO>tO2S8>!sO&>!#p3'!sO5uO2S8?!sO&?Q!&N/,!sO15UO2S8@!sO&@!#4u$!sO8VO2S8A!sO&A!sx>WO2S8B!sO&B!sx>XO2S8C!sO&CQ!&OY,!sO2YO2S8D!sO&D!w7=5]O2S8E!sO&E!tI=3MQ5]O1S8FO2S8G!sW&G!uK=3MQ8FO1S8HO2S8I!sW&IQ6C!sW>HO1S8JO2S8K!sW&K!sWAJO1S8LO2S8M!sW&M!sWALO1S8NO2S8O!sW&O!sWANO1S8PO2S8Q!sW&Q!sWAPO1S8RO2S8S!sW&S!sWARO1S8TO2S8U!sW&U!sWATO1S8!ys$W!sW&W!sWAVO1S8!yR$Y!sW&Y!sWAXO1S8ZO2S8[!sW&[!sW'!$GsL!s$/S8\eQ8\eg020S!t4$@Q5bg021]S8]Q1?O2S8^Q5eQ!s4$Q3mQ5jO4S8_Q3@Q!s@0n!s@&`!s@4o!s@&a!s@4pQ2MO4S8b!s@4q!sZ&c!s@4rQ5vO4S8d!s@4s!s@&e!s@4tQ1NO4S8f!s@4uQ1JO4S8g!s@35UQ63O4S8h!s@4V!sZ&i!s@4W!sZ&j!s@4XQ1LO4S8k!s@4Y!u`&l!s@4]!st&m!s@38F!tP&n!s@4HQ6CO4S8o!s@4J!s@&p!s@4L!s@&q!s@4N!s@&r!s@4P!s@&s!s@4R!s@&t!s@4T!s@&u!s@4V!s@&v!s@4X!s@&w!s@4Z!s@&xQ3AQ8^O1S8y!#=:@!s$9S8zO2S8{eQ8{Q44Q1!#pa+Q!%#,,Q3Nf0O4S8|!}0&|!#6b%S8}i2D1xpB112D!sb$!sh;!$&2$!sm%~!sm&~!sm'9!#GG$DS91!sk@O!sf$92!sf%92!sf+3!sf'4!$<r$95O2Q1?g022<S96g00Q2!%%L,f0O2Q8}epB012DQ44Q91Q95Q1?Q96g023U!sS$!t~$2Q90!sO/4!$i0%96g01AL!sO03!sO'!#DV&!uD2g0254S97!#D$%Z!#D$QT!#D$BX!s1,W!s1,VQ!#D$XU!#D$Q98!y?%3S9!#C0%99!wh&!y7997Q98!y1-3S9!#C@%9:!s_GO!sZ%!#CK%9;!sZ1!#8d&S9<eQ9<eg026:!w@&Y!w@RS!w@C!w55!#HM,!w@TT!w@QQ!~~23NQ1J!s=6!$KO%!sB8O!s=%!#3N'2S9=eS9>Q9=Q1Tg02=`!%%a%Y!wB$A!#;r$8MS9?Q1vO2O1S9@O4S9AeS9BQ9Ag02>jS9Cp,2fxQ1kg02@7S9DQ3a!u`$vQ3JQ3AQ1!$5V$9E!s3$>Q5cO1O1S9FQ5fQ8zQ9@p+01[Q!wrKU!wrCY!s1,!|?5!wrTV!wrDS9GQ3C!ws%Q1p!%=J%ZQ1rg02AES9HQ3wQ36O1S9IQ3@Q5cQ3L!$PC%!s4+!$9K%!s9'5Z!sB-P!sP0Q!sK,N!s/'O!s/'P!s/'[!s/'_!s/'F!s/'G!s/'J!s/'K!t,'v!s8'\!s/'L!s/'M!sJ'!%3|$!t_-`!t_,`!s=-b!sK0c!s40d!s40e!s40f!s40g!s40h!t9,Q!s/'R!s/'S!s/'T!z~$c!$_@L!s$;S9JQ3Ag02CXS9KO1Q8HQ!|h%!#DT'!#DC'!#D2'!#Cy'!#Ch'!#CW'!#CF'!#C5'!#B|'!#Bk'!#BZ'!#BI'!#B8'!#B#'!#An'!#A]'!#AL'!#A;'!#A&'!#@q'!#@`'!#@O'!#@>'!#@,'!#?t'8x!s/&!#3}-6C!#3}<!sB8O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=%!#H$X!s$cS9LQ3AQ9?O1!#<Z$Q9?Q9?!#<U$M!sA2!s%&cQ1?O2Q8]O2Q5c!sQ%NO9S9OQ3}Q4s!#=H$D_S9PQ4w!%CO$2S9QQ5eQ!s9,Q!sU$O4S9RO2Q1PQ9Qg02EiS9SQ1kQ!#=V%JQ9EQ9Fg02FkQ1p!#=A$g02H8Q1?Q9GO2Q9@O5S9TQ!%Db&8Q9RO3dQ5Bg02HXS9UQ16f0O1Q16f1O!#Ip$PQ16f2O1f1f0O!%]f$?g02I6S9Vf3f2O2Q!s/$!%FS$9W!#j}$!sN%Q9V!&{g$!s/%0O2!sh&6f3O1!sA$!%P7%S9XQ9W!sB&4O1!t$$!sB&g02I`!'0`%3f0n20!%Qt&12!s-%0i2E2b!$J_$Ei2F2b!$\Y$Fi2G1n!s1$GS9YQ!uW49XpB112E!s+$F!s+$GS9Zf0Q1;Q1qQ1VQ1pO1S9[Q!%7I%p!wI%!uR$!sK%!uT$Q1;Q9[O2O3dO4i2H1HpB212HS9\!'2n,L!%V;-g02JDS9]!#G#%\!#G#QV!#B3BZQ!#B>=!#B3SW!#KAR^g02KJS9_Q9OO1S9`!yU%@Q1u!v_$vQ!'&>$2LOS9ag02MXQ5fg02NaO2S9bQ9`O2O2Q1yO3S9c!$}Y%!%Ve'^!z/'d!#r-,0!vu%OeS9e!#GB%[Q9^Q9OO4!%ZJ4\!#C~%[Q1rO5S9f!%ZM-VQ3yQ!u;$PjS9g!u;&hO2O1g02QmS9iQ9^!se$g02S5S9j!sJ&kO3!%YB%!#L\$!z=$1O!%lg0!xe+]!xeRW!xeC[!xp?!xeTX!xeSlQ!xX0!x#5_!x#'m!x#2Q!wz+\Q9l!wz:]!wz&\!wz&n!wz5lQ!wm%Q9iQ9l!sv&!w[9!%`Z@^!t:&!&Np$S9o!t:-37!s@,!uc&!%^s;\!w]$!wW$!%^s:!&O>7S9pO!%my/!yP1_!yPRY!yPC]!s1,\!s1,[!yPZZ!yPSq!yPCa!yP'r!yP<^Q9q!yP:_!x<&^!x<&s!yP5q!yP/!sS&!yP4!wJ0`!wJRZ!wJC^!wU?!wJT[!wJStQ9`f1!wJ6Q!#=x$!wP&b!wP'u!wP<_Q9t!wP:`!wP&_!wP&v!wP+1!wP't!wP/t!sv&!wP1!}rAb!t2&!&QI$S9w!}r4a!}rH`!tJ$!w`$!}r;!&Qo7S9x!}r0!yH+b!yHR\!yHC`!s1,_!s1,^!yHZ]!yHSyQ9`f3!yH86!yH-e!yH'z!yH<b!v@&c!v@R]!v@Ca!vK?!v@T^!v@S{!{m:c!za&b!za&|!za+4!{m'{!{m/{!sS%!{m4!w>47!w>-f!w>'}!w><c!w>&d!w>R^!w>Cb!wI?!w>T_!w>S~!w>:d!w>&c!w>%:0!w>+!%O[&9~!w>/~!sS%!w>0!#4'@f!t0&!&Vg$S:1!#4'3e!#4'Gd!tH$!vi$!#4':hf1O2S:!#4-4:3!#>z0!y919!y9$:2O3S:4!y0<f!y0&g!y0Ra!y0Ce!s1,d!s1,c!y0Zb!y0R:5!y0:g!w~&f!w~&6!w~+!%RL&:5!y0-:5!sS%!y02!v_-g!v_&h!v_Rb!v_Cf!vj?!v_Tc!v_S7!v_:h!v_&g!v_&8!v_+9!v_'7!v_/!{r$g!v_/!|gAj!t-&!&YE$S:9!|g4i!|gHh!tF$!vg$!|g;!&Yk7S::!#=l0!xW'i!xW&j!xWRd!xWCh!s1,g!s1,f!xWZe!xWS;!xW:k!wO&j!wO&<!wO+!%ZH&!v-%k!v-Re!v-Ci!v9?!v-Tf!v-S=!z|/=!ux%!z|0!vG3l!vG&k!vG&>!vG+=!vG$6O1S:?!sH,O3S:@f0!$$C&!su$!s[4!v|'l!v|Rf!v|Cj!w/?!v|Tg!v|SAQ9I!v|+A!yV&AQ9KO1O3S:B!w+<m!w+&l!w+&C!vO+>Q!v|%!s@%!~-'ef0O1Q:@Q9YQ!#`|&37Q:?!#`t%36!#`t137!#`t':?!#`t%!#`o$!#3>&R!sM$6!#}0$T9S:D!s7%O2dO3Q:?O3Q!%s\$:!%r`$!u93o!u9&n!u9&E!u9+@!#4b$n!u8+0122S:Ff1Q37f0O6!ss5n!ss&!&an$S:G!ss+?!#5~%!&b0&g02T\S:H!#6s<20!ss&o!ss&I!#6s3o!#6sGn!tF$!wS$!#6s922!#6s8J!#6s&f@Q4!#4<&!v@/!tV&n!tVC@!tQ,p+01kO8S:K!tY1QfB!#Ge+21!t_5S:LO2S:Mf0Q44Q:KQ:L!tc$!'ef6@O5S:N!t]$!t+%|!%~P%l!{8%!&$M-!'c:%!wc&!&#p/:P!sN-~!si&k!sA%Q!s>&2!%y~$!%Cr$:RO2S:SO2S:TO2Q!&-s,f@!&-p$:U!'>p:@!&-m$:V!&-m$:W!sD3;O2S:X!&-j$:Y!sD3@O2S:Z!&-g$:[!sD3FO2S:\!&-d$:]!sD3NO2S:^!&-a$:_!sD3!uJ$`!&-^$:a!sD3UO2S:b!&-[$:c!sD3XO2S:d!&-X$:e!sD3[O2S:f!&-U$:g!sD3^O2S:h!&-R$:i!sD3aO2S:j!&-O$:k!sD3dO2S:l!&-L$:m!sA0gO2S:n!&-F$:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:uO2S:vO2S:wO2S:xO2S:yO2S:zO2!#3\%!#@C$o!'D:%!&$&-!xS'!#3>$p+01HQ:Uf8Q21!%y3%1wQ2!#8g$uQ1_Q3AQ1u!y]%{!#^1$!%vN$:WQ:z!t=34!t=127!t7/DQ:Vf8Q24!t7-4Q!s|2YQ:y!s|3;!s|2=!s|/@Q:Xf8Q2;!s|-;!s|3[Q:x!s|3@!s|2E!s|'f{Q:Zf8Q2@!sy-@!sy3]Q:w!sy3F!sy2K!sy+wQ:\f8Q2F!sy-F!sy3_Q:v!sy3N!sy2P!sy+sQ:^f8Q2N!sy-N!sy3aQ:u!sy3R!sy2S!sy+oQ:`f8Q2R!sy-R!sy3cQ:t!sy3U!sy2V!sy+kQ:bf8Q2U!sy-U!sy3eQ:s!sy3X!sy2Y!sy+gQ:df8Q2X!sy-X!sy3gQ:r!sy3[!sy2\!sy+cQ:ff8Q2[!sy-[!sy3iQ:q!sy3^!sy2_!sy+_Q:hf8Q2^!sy-^!sy3kQ:p!sy3a!sy2b!sy+[Q:jf8Q2a!sy-a!sy3mQ:o!sy3d!sy2e!sy+WQ:lf8Q2d!sy-d!sy0!sp1g!sp2k!sp+VQ:nf8Q2g!sp-g!sp-O4!s$;Q:Ne!u1$OQ:T!t?21U!#4o3+01m!#4p0\Q1|f8Q1!yz-1!yz4PQ:S!t'3W!t'3!#<`%n!#<`0!t8,XQ1}f8Q1W!t8-W!t83QQ:R!t83[!u=7l!t'1TQ1~f8Q1!zC-1!zC/g02U6Q!#=s'!#In'o!#InQi!#InBm!s1,l!s1,k!#InYj!#InPg02UTQ9JQ1_!um$1!#@W&f<Q1_O!#:D$<!#@l'2S:|O6!w8-!s>%!xE3B!w1,Q:|!sA%!sR,!sG'eQ1QfA!tH$f0O6i2I1ApB212I!zj,Ke!#DP$f:f1g02W6f1Q:{Q1xQ5Bf0O5O2i2J2Hr!t;$J!s+$0O4S:}O4O4i2K3Hms!sz$K!#JP$i2L4__rc!s4$L!sV$Ki2M4Hinv!s4$Mf1f0O2n211100001012!$-o%!sF$Hi2N3Hf!t?%N!sSEO2H!++h$O!sRC!s+$1!sL'0!sL-12D000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc0!s4$Ui2V3Hs!v$%Vi2W3Enl!tR$Wf0O1g00f1S:~Q3:O1Q3;!&R3$Q3IQ1yQ3KQ3v!&Rn'4S;0Q!&SI+:~Q3zO1!&R~2;0O4eQ3{O6Q!&Rl6!si,O3S;!s{$2eQ;2Q!&Rg$42Q;1!&P25!sP%3eQ;3Q!%}<'5lQ73Q!%c&-!%b::!%]QB!%@HB!s/%QQ7RO3O3S;4!%@V1S;5!%@Y6!%Ud-7cf3!%UZ,;6!s5/!%A$Cg02]4S;7!%-<U!%TV$\O2S;8Q5=Q7!%-<&O6S;9!%?7ZWQ!%\x/!%]yTh!sd\!%06DQ;8!%5?&;:Q7j!t9/[!%@@$!%@Ba!%@$5PQ1?f2Q!&i+%]XS;;!$;}%;!%|I$AQ2xf2O2!%^X$@Q7mf6!s0%1Cf8O!%^l,4f5O2!%?x9!#S&&!%?~Af0Q7|!%_/$p+01V!%RB05f:f=p+01P!%RG0!%Q^;!|'<!%^e1R!%p'$!sB%_Q;4O3!%IkB!%^L$!%^v35O2f5!|0,!|<PQ!{>F!%]>[!%IJ<iQ7k!%Hs^w!%[R0!sdQ;:!%I\::O6S;=!t#/!%[~%!{lV@i2X4__x!%Hv$X!|$6B!%R|:!|714!|7$Q!|2'!|/&1Bf3O2Q!%[<%!%IW,!%[x$!%IJ$!sP%!sF$dQ1e!|:%!%\<$8!sM':!sJ+!%\</!t3'8O2f<!t7+5!}>$!%\M;!}-C!%\Y$X!}:5!s+$B!}@%!%\h&!}C&!%\m<5!%\o$!}S%>!}S/!%0?$!%\t1!%\J6!w;0!#:84!s+$;6!%ha-f1!s2,!|jD!#9{\8O2S;>!#9{3?!|?[YQ!%]W^!%TeX!%\w3!#:[t>!#:['@Q7w!%Su5!%Swf!s+$!%So<;<!%]I$!%S\&!%SW&@f8Q!%SR,Q1Cf!$n;$f4!%SL<!#:RI!|>%!s+$C!|D&!%SE+!|G6!|:%!|8%<!|86!%]}0!%]H9!#4P2!#;#2^!#D5,S!#:lD!#Cy/af4!|r-!|~1!%]}F!|$]hQ!%]g^!{f@!#:[<!%]:`;@Q!#:D0!u&Q!#;B8;O6Q!%]H7!#;BV!|YAi2Y4__p6!s4$Y!y|B!#;K$3!#;K3f5Q!%pF&!|{&!%]F&4!%gU/!#:g&6O2f;!sV%=!sL$!#;T%1Hf5!}FC!#:pB!}R<!s+$Yf0Q7{!}[Ep+01X!}`-p+01RO?!}e2!%C?3!%3+%Q!%&D%!$vP$9BQ9AQ!$ur+Q!$um-1y!$um,;AQ!$u`3!$sV;Q!$sQ%8O1S;BQ9J!#{W&Q8HQ!$b0,!$ax,9NO9S;CQ;1Q4sQ!$aC3!s@$O4S;DO!$aC%Q!$a>1!to%!$`v/;D!$`v$Q!$\}<Q9]Q9^Q9_Q;CO1S;E!$ZN7Q9aQ9bQ;EO!$Z:';FQ!$Y{3Q!$Yv0;C!$,['!$Y\7Q9g!tD&G!$<e'!$YR$Q9j!s@&HO!$YMH9lQ!u20;FQ!$ViB!tm/!$VO7!te-!$VO%!t]:!$4m5!$V509p!$V5-!$U7:9q!u:5!$RSA!u:/!$R97!u:-!$R9%!u:4!tL'tQ;E!$Ol,;FQ!$OOB!tL/!$O57!tL-!$O5%!tL2!vX7w!vX4!$Ns'!$Mu49yQ;E!$KP,;FQ!$K3?9{!u+0!$HL7!u+-!$HL%!u+4!t:+!$H/>9~!t:/!$EH8!t:-!$EH%!t:0!v>6!$E-0!v>$!$E-'!$D,4;FQ!$Cq?:5!tr0!$A27!tr,!$A2&!tr2!$A2/:7!sx0!$>K7!sx-!$>K%!sx-!uj79!uj4!$>1'!$=3<:;!tX0!$:L4:=!tX/!$8#%!tX0!s`%!$7028O1S;Ip!$7e-;J!$7eD:AQ;B!t=$!$5'2!$4i/!t$%!$4i6;J!$4i/9Q;IQ4!$4i$8O!$4i19!$4i';I!$4i=8Q1TQ!$4d%8!$4d$;I!$4d';IQ!$3x$9!$3x,!$3^0!wS$!'nh'!$3Y4!$3?0!sT$!$3?'!$2AF!sX$!$2A':Mf0Q!#kj$!uD$!#kc%!s+$!#k[%!s+$M!#jRGN!sLH!#kFc!tl$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sp$Wf0O1n10212212001021112P1112G!sN$!'&\$0!$G\@R!#?v%!+ZJ5p+01N!&G{$!+ZPDp!#BB&O!s]%!$G`9!+Z\Aei2Z4Hmc'!u1$Zi2[4Htt!s4%[i2\4Hsp!s4%\i2]2_!vs%]i2^3HS'!s3$^!w$7!wN%i2_3HL!sf%_i2`2K!tG%`i2a3K3!$xe$a!sf+0!x69i2b3K3!s3%b!t;=!sS'c3K!#IJ%c!sSEd3K!#I}%d!sSEe2K7!s2$e!sREf2K!#J?$f!sREg2K!#_M$g!#t,Dh3K1!tS%h!sSEi3K1!tT%i!sSEj3K1!#x2$j!sSEk3K1!x:%k!uVEl3K1!xZ%l!sSEm3K1!s3%m!yo?n3P2!sM%ni2o2P!x`%o!u0+!yb<p3P1!x`%p!t[Eq3P1!&7n$q!sSEr3P1!x6%r!sSEs2P!tT%s!sREt2H!#6=$t!v0?u3Hb!#{9$ui2v2Hj!s2$vi2w3H!#xW%wi2x2Hc!s2$xi2y2H!%&m$yi2z3HR!#{J$zi2{1s!s1${i2|1!sn%|i2}2!sm&}i2~1!sl%~!s+$Gi301mpB0130i314reg!sg$31o").
Qed.

(* [comment removed for export] *)
Lemma rep_arm : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> k + 1 < mn -> mn < 10 -> 0 <= mx <= 138 ->
  sbs_ok PBL s (repeat (BC c, BL c) (Z.to_nat (k + 1))) ->
  let s' := sbs_run s (repeat (BC c, BL c) (Z.to_nat (k + 1))) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_2p.FXG.Walk.CI m0 m' s'
    /\ GREGS R n c nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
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
