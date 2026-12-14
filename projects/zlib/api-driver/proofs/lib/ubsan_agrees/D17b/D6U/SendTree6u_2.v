                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u TrApi6u CompressBlk6u_1 SendTree6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6u_2 () := KReplay.lz_vm "#$SqC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6U<SendTree6u_12CI!ud25Logic3and00C9!t6U2E17BitsLib2BR!tx`6Segs6u8s6u_segs!y^>Z02!v3m4PURE!urZ6MemRel9!s7$_out!wrnGI!ssm5DREGSC56Stdlib6ZArith6BinInt1Z2le!w4@1!s`>t!sB<3add!z,82ex00I8!uSU6CatSim6msteps00C!sjV8PropExec4mkstK!~~D!#4;,!u9-4True01!{Wg7s6u_romC<!x\j23FXG4Walk5RREGS!wJ:q!#5Q=4bool!~p\9SymEx2Tac6reg_in!{/nCLOBIK!u-A2!y-agetrC!#8Ae9SendModel4BINV!#9<s7tree_id!#8pX!t%36ZIface3ar!ush!tx6fc!t#zdl!uwn7arr_len!tzt>ds_pending_buf!yxhTree!yx$9!v#$lens!u-t;ds_bi_valid!t't9!t'%buf!#9=<pow!tFt:!wS,!#A,a3BRH!siZ8DSLayout8dsl_SIZE!soc=p!yy/!#8G8or!#8#[!#@}%;sub_franges!v\b6BR_out!unc;dsl_scalars!src:dsl_array!sqd9dsl!wW$A!w7a6mappedC!#I27notK!#L1B2!wmb8BR_cells!u>a4cell!t{<3nat!#O=-!sE71!tOa5!u;%!#8|qge!{#[7TreeMem9!z-%!#:hi!#8e+4tof!#9`q5tsize!ufjfcK!#AL{3!|=86eq_ind!#9d;>pow_pos_nonnegI!#Is<0!sj<:pow!sf&!#F$<list01I4!sj&9micromega:ZM!s1';!t#%!v5$!#H|>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#P\3!uq31!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#Og:1!#M_A1!t:A=!t:0C!yw<4fin!#:[88!}D%_!#K9t=ds_bl_!#J>&!#E3;mul!#QT_:TreesApi6u:call_frame!t>=sub!#Rll4Htt2!t:<6modulo!t=`7Tr!uR$6ubt_S8!srn1!srh7ubt_pb!ssi8ubt_win1!#IFcp_wind!#K~X!te49ubt_strm!tfd6p!sn$!tdq8!{6m5KREGS!u\Z:!#\d$Expr2zw!#50+5Lists7ListDef6Forall02I!#DwY!t4%8sideco!#jU]!so+c_deno!#DpZ!#_R+3mkEC!#Gc;app!#?rA2!tPd6NoVa!#H,X!x~93stF!v6eF0'K!x[j1K!#u_?5Instr;branch_!sX$4K!{4d4e!#@5$!soj2!sok!v'U2!sXT5!t{k9!xqk5!#4Meed!#H>E8!sJF5!sJF3!#EpH!sM7!#KQ:!syE5Psatz!#G_7!s{;2!s{K6!s{N!#He6!#Le+3!sD@1!v{F6!#J8D4!wFI5!spE!sIF7!#Xn`<cell_read_a!#x#<6of_n!sF>9mod_small!#q?_3rdn!#]pC1!$,q:?!s<26BvBase=bytes_le_to_Z!#>dB1!#=s`9scs!#=ti=!t`%_of_rev!#O873and!u$\!t8,7pins_ok!#TS<prod00I!#7@i0K!t7A1C!wk:3nth!#3:J5!sOK7!t<,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#P+<;le_preorder!wE<:comparison!vZ>!sL/2!#:Qevv!yod8vb_goals!uQ<3nat!#zlh;LmatchModel8pb_range!#Vc~_fc!w+e3vf!}ve8f!w,&!~herg!sp$!#MA`6regi!zj$!smh!#79a7flat_ok!#M@<snd!t1a6sok!t0@fs!#8^d8!wb&!xTe;symex!#a`$!#NyoC!x_a9sym!$@o%1!z@bsentry!#:Q[!t_5!#UKa3run!w~e!uK$!t_%!z&<6length!$DO=N00C!$:c?;bv_unsigned!sPA5bv_eq!}Vbregs_ok!}9c_reg!#5Xechanged!soesr_pins!uMa5sr_i!#4Lbinv!v~d4s_pc!sia9mem!#GB_!v2+_log!zWA4BvWf!#ol9x!#E7-!#nY1tra!wyc6s!#~^$3!tn%7tactics<f_equal_help!ytd:!$A]$_sub".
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
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 112).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr112 : call_frame F mem S PB PBL sp 112 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := sth_ub _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 112 <= sp <= 2 ^ 63 := proj1 Hfr112.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
(* [comment removed for export] *)
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6u_1.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6u_1.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6u_1.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6u_1.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.KREGS S sp t mc).
Local Abbreviation HREGS := (SendTree6u_1.HREGS S sp t mc).
Local Abbreviation DREGS := (SendTree6u_1.DREGS S sp t mc).
Local Abbreviation GREGS := (SendTree6u_1.GREGS S sp t mc).
Local Abbreviation JREGS := (SendTree6u_1.JREGS S sp t mc).
Local Abbreviation FRAME := (SendTree6u_1.FRAME sp).
Local Abbreviation cnts0 := (SendTree6u_1.cnts0 ds t).
Local Abbreviation SNEXT := (SendTree6u_1.SNEXT mc).
Local Abbreviation Htt2 := (SendTree6u_1.Htt2 F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation HT2 := (SendTree6u_1.HT2 F mem0 mem S p PBL ds ra sp t mc HH).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [SendTree6u_1.stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; st_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6u_1.stF ds t) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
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
  pose proof (arrays_dl s6u_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hfr112 as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE in HfS, HfP;
  pose proof Htt2 as Htt2'; open_ubt HUB.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | f_equal; change (2 ^ 3) with 8; assumption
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
  | first [reflexivity | vnorm; apply srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'u; [vrange | vwrap | lia].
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

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K20 & K21 & K22 & K2).

Local Ltac dregs H := destruct H as (HK & P23 & P14 & P15 & P25 & P24 & P26 & P27 & P1).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition RREGS (R : bvmap 5 word) (n c nl j : Z) (s : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl /\ getr R 25 = zw j
  /\ getr R 24 = zw (S + 2748 + 4 * c) /\ getr R 1 = zw (ds_bi_valid s).

Local Ltac rregs H := destruct H as (HK & P23 & P14 & P15 & P25 & P24 & P1).

Definition DP (plp : list (Z * expr)) : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.KP ++ [(23, EVar 39); (14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, EAdd (EVar 41) (ELit 1)); (24, EVar 41);
         (26, EVar 43); (27, EVar 44)] ++ plp.
Definition RP : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.KP ++ [(23, EVar 39); (14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, EVar 46);
         (24, EAdd (EAdd (EVar 32) (ELit 2748)) (EShl (EVar 39) 2)); (1, EVar 35)].

(* [comment removed for export] *)
Lemma rep0 : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> k + 1 < mn -> mn < 10 -> 0 <= mx <= 138 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x11c)) : word) m s6u_rom)
    /\ RREGS R n c nl (k + 1) s
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6u_2 ()) [] "#0^_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1CQ!s%4g005mp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsf9f8f7O9g007:S1Dg007US1Eg008WS1Fg009dS1G!uE11!uZ71!s/11!ul+HO1S1IO1S1JO1!s$,S1KO1S1L!s:/O1S1MQ!t=61Q!sO5NQ!tf91Q1K!sR1O1S1O!v#<f9f8O;Q!us$:BS1P!v>/8O3g00;QS1Qg00<Y!sa1O3S1Rf:f9O3O2g00=fS!sE$Sp,2spp,1tp,2mcf<f8f7f6f5f4f3f2O<!t<%?6S1Tg00?RS1Uf9O2Q1Tf9!sY$O2O2Q1DQ1TQ1Uf8O2S1VQ1Tf8!uk$1!s%'!w%&WO1S1XO1S1Y!s_+Vg00@0S1Z!sZ&2!s%@;!vP3!t#%[O1S1\!sz%VQ1Zg00@LS1]f9!sz$3O1O2f7O2Q!t5/!{y$^O1S1_!u;/:!uV%:!sM'!wt+!{x$`!tC,aO2!vl$@iS1bQ1>!s%$Dg00ACS1cQ!zT$BGS1dp,2fxfEg00CIS1eQ1<Q!ziE1!tH-!ts$f!tF'g!tQ,h!v#3ig00ClS1jO3S1kfCg00DHS1lO5Q!tV'0Q!tQ3!t9/!sx4mQ!ss%nfCQ1lO5O3!u[%ETS1of0fAf?f>Q1]f=!w1,S1pfBO6!~w$5O1S1qg00FmS1rg00GGS1sg00GgS1tf0g00HoS1u!vi$J?S1vO3S1wQ1r!#3i$J_S1xf2f!s}$yQ1xfGf1O2O3!#3h$i201rpB1120O2O2i211RpB0121O2!sH%!s+Mf0Q1EQ1FQ1MQ1NQ!}B?;f:!}B$Q!}=1;O3Q1QQ1Rf=f<O3!ym&!sI0<!sI+>f=O3Q!}?8@f<f;f:!#5M$f6!}?$!z]&=!z]%=!}56<O2S1zQ1Tf<Q!|p-zQ1Zf<Q!|-'zQ1ZQ1pf;!{u%<Q!{e1>O2S1{Q1Tf>Q!{I%Q!{D-Q!{?$!yb+IQ1kfGQ!yv3n!s:&!yB$Q!y=$EfCfBQ1]fA!}H-FO6Q1qQ!x\'Q!xN%K!xN/!xI,!xD_!wH0>!wH+Af@!wH;Cf?f>f=!wN'!wH/@!wH%@!wH6?O2S1|Q1Tf?!wH/|Q1Zf?!wH+|!wH$]f@!v%->!wT%?!wT2A!t:%A!wQ&f9!uB2H!}E'KaS1}!z[&I!sh$g00M4S1~Q!}+$NOS20g00O^S21fJf0O2Q21!sk%0O2S22O3i222t'!w8$!tQ%~Q1rQ!s]$Q7S23!s]'3!s]-4!wo$!sW'r!#=e$RPS25!s1%ScS26fIO1O2!#:&&g00UCS27!s<%!yxBNQ1kfL!yx6L!yx3JfHfGQ1]fF!vu-K!yx8P!yxAf0Q!vj+KO!v%0Q21fM!u|%2!up0!sF+3!sF'!v85Q!v3$Q26fL!v-/Q27!s7%!yF+!t;-N!t;BN!t;EM!t;3!s7$!w<@RQ1kfP!w<6P!w<3NfLfKQ1]fJ!w<-O!w<8T!w<E!uo-P!uoBQ!uoEP!uo3P!uo'!sq1R!sqEQ!sq3!s7$!v`>VQ1kfT!v`6T!v`3RfPfOQ1]fN!v`-S!v`8X!v`N3fT!uMET!uM3!s7$!sO6U!sO3UO1!ut>ZQ1kfX!ut6X!ut3VfTfSQ1]fR!ut-W!ut8\!utE!u'1W!u'3XO1f=!~:,Y!ua&!#6k%g00V[S28fZ!u{%TQ!s2%!tg$9O1S29!yT+!sY,X8S2:!sY'ZQ!s2%g00YSS2;!#BC&!#F~$2<Q29O2S2=!#9+/g00Z0S2>!tF-!s2$!u0&!#5xB_Q1kf]!w26]!w23[fYfXQ1]fW!w2-\!w28a!w2E!u4&Q28f\!vO-\O1Q!vG5Q2:f]!vB-]O1Q!u}2Q2>!sI'T!s2&!ux1!st1^!st-^!st9^!st-^!st/!vl>cQ1kfa!vl6a!vl3_f]f\Q1]f[!vl-`!vl8e!vlN:f`!uP-`!uP9a!uP-a!uP/p,3HLbg00[L!#F;$!#Om/4!vc/p,1SO2S2?!s5$]p,1Sg00\OS2@O2S2AQ2;Q2!#JE$!#J?$XO1S2BO1S2CO1S2DO2S2EO2O2S2F!t#/g00]XS2Gp,1pO1O2S2H!t1%Q!s:'!t~'S2IQ2EO2S2JO2S2K!#@D$^fS2L!uS$A!sX+!ud&I!u'%O2S2M!sS%_@S2Np,1F!u9&!#LE,^O1S2OO1!tR%P!s@$8O1S2Q!x4%!s^;!#M'1!s2+4O1S2RO1S2SO1S2T!#M8%2UO1S2V!#MH'2WO2S2XQ2<!t5A1Q!s[/YO2S2Z!sE$7O1S2[O3!s`'!vT23!{v%S2\O2S2]O2S2^!{7>hQ1kff!{76f!{73dfbfaQ1]f`!{7-e!{78j!{7D2FQ2^!uu$KQ2]!tn>lQ1kfj!tn6j!tn3hfffeQ1]fd!tn-i!tn8n!tnE!te%DQ2MQ2\!tn>pQ1kfn!tn6n!tn3lfjfiQ1]fh!tn-m!tn8r!tnEMQ2\g00`J!#QGHpfofd!#ZO&aPS2_!s^/fp!sU'foO8!sK%b\S2`Q1F!sB%fo!~|%27foO1!sH%cgS2a!sH'p!sH'1Q!tT-fp!#KG&e1S2b!sr%Q2@!{a&bfp!z}4!#U,$f6S2c!v2$A!sq'0O1g00fOS2dQ1@O1S2eO3O1S2fQ!sQ'!vW$1Q!s?%!v\%i231x!va$!|#&!s$'!tO$!u|1q!u|+p!u|$Q!uw%!s=$fp!uw+p!uw$Q!ur%q!sV&!ur6q!u\+q!um3q!um7Q!u@/s!u@4!u;5!zU>uQ1kfs!zU6s!zU3qfofnQ1]fm!zU-r!zU8w!zUE!vo1s!vo+r!vo/t!vo$s!vo+s!vo/t!sV$s!vo7t!v^+t!vo3t!voDv!voH!tq'u!tq$t!tq+t!tq/u!tq$t!tq7u!t`+u!tq3u!tqDw!tqD!x`>yQ1kfw!x`6w!x`3ufsfrQ1]fq!x`-v!x`8{!x`E!vM$w!vM$v!vM+w!vM/x!vM$w!vM7x!v<+x!vM3x!vMDz!vMF!t\$x!t\/y!t\$x!t\7y!tK+y!t\3y!t\D{!t\B!x%>}Q1kf{!x%6{!x%3yfwfvQ1]fu!x%-z!x%7p+01@!x+E7fz!v;/|!v;${!v;7|!v&+|!v;3|!v;D~!v;D!tP'}!tP$|!tP7}!t?+}!tP3}!tPC!v,'!tS=!wf=p+01BQ1k!sj$!wl5!s=,!wo-}f{fzQ1]fy!wo-~!wo;D!woEaQ1F!t8$!v>$~!v>6p+01A!v0'!s3$!vD2!s:$!vGGC!vGB!tG6B!t3/B!tG6B!tGGD!tG>!wfAF!wf&D!wf9D!wf2!tt%!y&$~Q1]f}!wl,!uw$!wo;H!#NhD!v83D!u|/E!v86E!v8GG!v8@!sq'F!t,6F!t,GH!t,<!w=AJ!w=&H!w=9H!w=6!{+$D!w+$Q1]p!|j%!wC/G!wC;L!|4E!uh$H!u|6I!u|GK!u|>!so'J!soGL!so:!vkAN!vk&L!vk9L!vk6J!uf%+01G!vk&F!vk1K!vk;P!vkJL!ufGO!uf:g00g1!#KgG!uv$p+01Mp+01B!#Kp&h9S2g!#5P%NQ2Pg00i<S2hQ!s%7g00i[S2i!#S8$jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pQ2>!t=$O1O5!xL$!t5,!#T9%!#_r$qQ2!#Kj+!sQ42XQ2jQ2:!sq;2ZQ2lQ28!sF+g00j:S2r!sH,!t%&!w}'!uA$i!w4'g00k>S2s!#c8$!sl'2O7!#<#/!t>'OQ2PQ!uQ+N!t^4OQ!uE@O!uE0!se8!uE-!sF%!u@+O!u@BQ!u;/N!u;/!{{AS!{{&Q!{{9Q!{{6Op!y^'L!{{&K!{{1P!{{;U!{{E!v''Q!w20P!vK4R!w2AR!w20Q!sF7!w2-Q!w21R!w2OQ!w21!t2-S!tqAS!tq0R!sF7!tq-R!tq1S!tqOR!tq,!x{AW!x{&U!x{9U!x{6S!uz$p+01P!x{&O!x{1T!x{;Y!x{MU!vhAV!vh0U!sF7!vh-U!vh1V!vhOU!vh/!t0-W!tP0V!tP4W!tP0V!tP1W!tPOV!tP'!x8A[!x8&Y!x89Y!x86W!uW$p+0!#h^$!~z%!x8/X!x8;]!x8MY!vG0X!vG4Z!vG0Y!vG1Z!vGOY!vG,!t--[!t-0Z!t-1[!t-OZ!t-%!wMA_!wM&]!wM9]!wM6[!u3$!v<$!wM&W!wM1\!wM;a!wMM]!u}0\!u}1^!u}O]!u}%g00lQS2t!si&_p,!~x%^p,1tfVO6!t,,_Q1]!#oW+mZS2up,1tO1O2S2vQ2<O2S2wQ2[Q2jg00nmS2x!sG%!tG'3!t$+O2!tK%10A!t+&`!tH'_g011JS2yfW!tL/`!#?e'uQ2y!tC%z!t;%Q2x!s9$!t5'1!t|%2y!t4%Q!uT+a!t2'`Q2yfX!t,/aQ1]Q2z!u<$!s|93!s_'!u2+2eS2{!#~s$!t+'tO2!s7$!s}'cQ!v0'Q!v'1!$1|$|O7i241a!xY$4f!$2B'!sp%S2}f|!w%&!ty-b!sz;Q2}!uf%!tc%1!sS&y!tb2d!#pb611Q!$@o$S2~!#pj%30O2S31!t9&1!$E--7O1S32O1S33!sQ%4Q2|O7!u=,!$58$!tJ$S35p!#RF$y!u>1cQ!t'+34!u8&35!u8/3!va&!u83eQ1]!sc$<O2S36!sk-!tS03!tS/7f~!tP4dQ!sc0!tP%7!xL&3AQ2<Q2DO2Q1ZQ1U!y1%!#yA%!s<-EO!$;a/!sH'!ti$8g013iS39g014E!sv%f1O3pB0000i252H!xj%5Q38Q39!sc'!sz/125Q1ji268__sat113pB2126i27!s8'4!s8$7S3:!sj$Cg014iS3;g015IS3<O1g0165S3=Q!s3'US3>Q1Cf1O2S3?g0173S3@Q1C!sE$7QS3Ag0185S3B!s;'8`S3Cg019?S3DQ3Dg019_S3Eg01:?S3F!tG%:jS3G!s1%;MS3HQ1CQ13O2S3Ig01<0S3J!s9$!$I[&!z,,KO2O3g01<SS3LQ!sk$!s+'IQ!s\%!zQ%MO3S3N!s9&!w/%OO3O4g01=:S3P!x,$=ZQ!u1&Q3EO2S3Qg01><f0f2g01>nS3RQ1sg01?HS3SO2S3TQ1r!s9&hf0f2O2Q3SO3dg01@T!u&$Uf1O3O4S3Ui284__ff!w?$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xZ$;!sr$r!s+$]f0Q3KO2!#6Y$f0!uX&V!uM$O3!xm$;f0p,1SO1i2<7__arith!s}$<i2=;liafast_de!tI%=!t%+!~B$3KO2S3WQ36!vz$A3S3X!vh$6!v[$!{p'gf0!{o2g01AQS3Y!|R$O!y=$ZO7i2>1z!u<$>f1Q3Wf0!|^/fQ3W!sm,3ZO7p,3HspQ1!$$q$!#~i1WO1S3[O1S3\!xr']p,2spO2S3^Q1T!s3$!$$x$3_O2S3`p,3Htt!sv41Q!$V;+S3aQ!#:8+!sQ']!s:+g01C0S3b!tw$!#6>%O2O2S3c!tp1!$N]-2Q2RO1S3dO1!s$22!t[-3O1!sy-Q1T!#7G+!#6=%2!#6C,`!sn/S3eO2S3f!tX%g!$,h$mc!t''U!$Fs%S3h!$FC$!s6$!#?F+!tE-S3iO2p,6Hfr112g01CM!#V\$3mem!#<0$!#W_/!w'%3]O7Q1DQ3`Q1!$&Z&g01D`S3j!sH+2S3kQ3]O3S3l!sM$b!s|%Q!s=+m!s=$!$,\&3k!u|$!$IY&!$,X$3n!sG'I!sG0!#JC+!sL$oO2S3!xx$qO2S3r!#C6@o!#C6%m!#C68m!#C65!sV$ip+01h!#C6%g!#C60l!#C6921!#C6C3`Q3r!vm$lQ3q!u1@23!u1%21!u18!s=&!u11o!uJ$!tr$!u1&k!u1020!u1;5!u1E!u$%DQ3mQ3p!u1A7!u1&5!u195!u1523!uJ$!tr$!u1&o!u114!u1;9!u1E!u$%DQ3nQ3o!u1A;!u1&9!u199!u167!uJ$!tr$!u1%23!u118!u1;=!u1EnQ3og01E=!#a@/!}i'p!$em0p,2ra!$S?0p,2HH!$S4'3c!#9?%s!v,$f!#8b$g01FLS3t!#5a'!#@a%UO3S3uO2S3vO2g01Fl!tB-HUBO3!#9J%3!$#E%Q!s\&g01H8!sR5Z!$;+'g01ID!sG9!~M-g01JQ!sL9g01K_!sN-Lh!sN<N7S3w!sQ-O>!u<<Q!sO'!uA,Q1Dg01PMS3x!s]%!v{0+02D!#RO$!xH&!xE$DQ1eQ15Q1GQ2SO1S3y!$`B$3z!tO$Q]S3{p+02>O1!y`&!sc9!#;J$|!sc&}O2Q3{!yx&!$WQ,O1S3~!sn>Y!sf%40!sf$!z5$!tFB!#:/%HO1S41O1S42O1S43!sn&4!tV/<!tV/!s{A2Q4!#:p$45!sp&6!t`+<!scCJO1S47!s^&8!s^+;!u@FI!tC%9!sc&:!sc+:!sc%!s`:3O1!sX&;!sX+?O1O!$5+3!#3T>!#vd%2!#vd82!#vd52Bp+02@!t<$!w&&>!#3T0!#vj:2!#vjAp+020Q!{,;F!{,5GQ3z!uq+A!w07GQ!zT1C!zT04<!sX7!zF-@!sz9!yx1?!yxAGQ!y]-?!sH:!yG,>!sH::!|'3!sE1!xq,B!xq7!su1H!vV/B!t?7H!vV2D!vV1=!sX7!vV-!wR8H!vV&~!sA86!w;AH!vB/?!sH::!vd3!sE1!vB,C!vB3!|3A!#{Z%2!#{Z82!#{Z52F!vT$!t:$!va&!#{Z02!#{Z:2!#{ZD!uM/J!x9/D!v67K!x92G!x91>!sX7!x9-!sz:!x9$!|N7K!x9/C!sc:8!z<AK!x9/A!x94K!x9/F!x95!ss1L!uv2H!uv1?!tM5L!uv/E!to7L!uv&=!sA86!v[AL!uv/C!sH::!v@3!sE1!uv,G!uv1!{/A!$#v%2!$#v82!$#v52J!vR$!t8$!v_&!$#v02!$#v:2P!{/PN!wm2!$gD,S4!~q8O!wm/H!sH:!wm$>!sA86!vb1!sH68!y|1!sH6:!y>3!sE1!wm,J!wm3!sq1P!uB/I!t;7P!uB&?!sA86!v#AP!uB/G!sH::!ud3!sE1!uB,K!uB/!z/AR!z/&P!z/9P!z/6Np+02L!t6$Q4@p+02O!yx;T!yxPR!w&/K!u{7S!#=p1K!#=p@S!w>/!sw;8!xq1!sH6:!xg3!sE1!w>,N!w>1!so1T!u22L!u2AT!u2/L!sH:8!uTAT!u2/J!u24T!u2/O!u2,!yHAV!yH&T!yH9T!yH6Rp+02P!t4$!us&!$p#,S4Ap+02S!yZ;X!yZPV!w++4!#@r7W!vu/O!sH:8!x@1!sH6!vu,M!vu4W!vu/R!vu/!sm1X!tY/P!t77X!tY/O!sH::!t{3!sE1!tY,S!tY'!xNAZ!xN&X!xN9X!xN6Vp+02T!t2$!xN&R!#9y0W!xK;\!xKPZ!vP/R!v-7[!vP/!sH;!vP,Q!vP4[!vP/V!vP,!sk1\!t5/S!t57\!t5/R!t54\!t5/W!t5%!w]A^!w]&\!w]9\!w]6Zp+02X!t0$!w]&V!w]1[!w];`!w]P^!v+/U!v+7_!v+/U!v+4_!v+/Z!v+'!si1`!si/V!si4`!si/[!sE%!vm?b!vm&`!vm9`!vm6^p+02\!t-$!vm&Z!vm1_!vm;d!vmPb!u`/X!u`4c!u`/^!w47d!#W&&_!#V}%B!sV%,1S!sU@G!#nH$4C!s]&D!s]$Q2vO1S4E!s_@!#['$F!s_&G!t>&2mc!t?B1IO1S4H!s^&I!t?%!$#&,1!s%02C!#o<,4JO1S4K!#JC$L!t4=2!#ZU&M!uE&XO1S4N!teA`O1S4O!s_&P!te&!t^44!%J5,S4QO1S4!v_$S!t'A4O1S4T!t'&U!t'&U!vHCHO1S4V!s\&W!s\%3!tG$X!s_AWO1S4!#`Q&Z!uB,2Q!$&A%4[O1S4\!sl@3\O1S4]!sl&^!vi&9O1S4_!tMA1Q3[!t5%`!sd&a!tR+2BO1S4bO1S4c!slA2Q1X!sl%d!sl&e!tR&!u3$f!sd=4b!sW&g!tE+3!yJ$hO1S4i!{vAOO1S4j!sg&k!sg&_O1S4l!t~AfO1S4!%GO%4n!yW;1!#w^1!s%~!s%94QO1!s$~!s$$S4oO1S4p!yvAdO1S4q!vO&r!vO&YO1S4sO3!~79<!sT&t!{s&kO1S4u!#_B2!s$3!#8f@f!#8f%d!#8f8d!#8f5bp+02`p+02_!#8f%^Q!#8f/c!#8f:h!#8fAM!un0fQ!#7oAgQ4DO2Q!#7Q6gQ!#7;BgQ4IO2Q!#6H6gQ4MO2Q!#626gQ4PO2Q!#5H6gQ!#52@gQ4WO2Q!#4l6gQ4ZO2Q!#4A6gQ4^O2Q!#3{6gQ4aO2Q!#3P6gQ4eO2Q!#3,6gQ!~w$!~g7gQ!~Q$!~I7gQ!~3$!{;7gQ!z}$!zu4gQ!zg$!z_G!sw1h!xE=h!xEDh!xE=h!xE=h!xE=h!xEBh!xE=h!xE=h!xE=h!xE=h!xE=h!xE=h!xE=h!xE=h!xE:h!xEI!#3|@j!#3|%h!#3|8h!#3|5fp+02dp+02c!#3|%b!#3|0g!#3|:l!#EdOj!z<=k!z<Dk!z<=k!z<=k!z<=k!z<Bk!z<=k!z<=k!z<=k!z<=k!z<=k!z<=k!z<=k!z<=k!z<:k!z<K!su1l!x$Dl!x$=l!x$=l!x$=l!x$Bl!x$=l!x$=l!x$=l!x$=l!x$=l!x$=l!x$=l!x$=l!x$:l!x$G!#3<@n!#3<%l!#3<8l!#3<5jp+02hp+02g!#3<%f!#3<0k!#3<930!#3<On!ywDo!yw=o!yw=o!yw=o!ywBo!yw=o!yw=o!yw=o!yw=o!yw=o!yw=o!yw=o!yw=o!yw:o!ywI!ss030!w\<30!w\<30!w\<30!w\A30!w\<30!w\<30!w\<30!w\<30!w\<30!w\<30!w\<30!w\<30!w\930!w\E!~S@32!~S%30!~S8!s=&!t^&!~S&!~l%p+02k!~S&j!~S1o!~S;4!~SO32!yS=3!yS=3!yS=3!ySB3!yS=3!yS=3!yS=3!yS=3!yS=3!yS=3!yS=3!yS=3!yS:3!ySG!sq14!w?=4!w?=4!w?B4!w?=4!w?=4!w?=4!w?=4!w?=4!w?=4!w?=4!w?=4!w?:4!w?C!}jA6!}j&4!}j94!}j532p+03!}t$o!}j&n!}j033!}j;8!}jP6!y6=7!y6=7!y6B7!y6=7!y6=7!y6=7!y6=7!y6=7!y6=7!y6=7!y6=7!y6:7!y6E!so18!vz=8!vzB8!vz=8!vz=8!vz=8!vz=8!vz=8!vz=8!vz=8!vz=8!vz:8!vzA!}0A:!}0&8!}098!}066p+034p+033!}0%32!}017!}0;<!}0P:!xq=;!xqB;!xq=;!xq=;!xq=;!xq=;!xq=;!xq=;!xq=;!xq=;!xq:;!xqC!sm1<!v]B<!v]=<!v]=<!v]=<!v]=<!v]=<!v]=<!v]=<!v]=<!v]:<!v]?!|NA>!|N&<!|N9<!|N6:p+038p+037!|N&6!|N1;!|N;@!|NP>!xTB?!xT=?!xT=?!xT=?!xT=?!xT=?!xT=?!xT=?!xT=?!xT:?!xTA!sk1@!v;=@!v;=@!v;=@!v;=@!v;=@!v;=@!v;=@!v;=@!v;:@!v;=!{gA!%U[%3!%U[83@!{g6>p+03<p+03;!{g&:!{g1?!{g;D!{gPB!x2=C!x2=C!x2=C!x2=C!x2=C!x2=C!x2=C!x2=C!x2:C!x2?!si1D!uv=D!uv=D!uv=D!uv=D!uv=D!uv=D!uv=D!uv:D!uv;!{$A!$a7%3!$a783!$a753Bp+03@p+03!$a7%3!$a703!$a7:3H!{$PF!wm=G!wm=G!wm=G!wm=G!wm=G!wm=G!wm=G!wm:G!wm=!sg1H!uY=H!uY=H!uY=H!uY=H!uY=H!uY=H!uY:H!uY9!zFA!$_J%3!$_J83!$_J53Fp+03Dp!~Z$!zF%!$_J03!$_J:3!$_JO3J!wP=K!wP=K!wP=K!wP=K!wP=K!wP=K!wP:K!wP;!se1L!u<=L!u<=L!u<=L!u<=L!u<=L!u<:L!u<7!ydA!$^#%3!$^#83!$^#53Jp+03Hp!}Y$!yd%!$^#03!$^#:3!$^#O3N!w3=O!w3=O!w3=O!w3=O!w3=O!w3:O!w39!sc1P!tw=P!tw=P!tw=P!tw=P!tw:P!tw5!y&A!$\z%3!$\z83!$\z53Np+03Lp!|X$!y&%J!y&1!$]1:3!$]1O3R!vn=S!vn=S!vn=S!vn=S!vn:S!vn7!sa1T!tZ=T!tZ=T!tZ=T!tZ:T!tZ3!xHA!$[z%3!$[z83!$[z53Rp+03Pp!{W$!xH%N!xH1!$[w:3!$[wO3V!vQ=W!vQ=W!vQ=W!vQ:W!vQ5!s_1X!t==X!t==X!t=:X!t=1!wfA!$[:%3!$[:83!$[:53Vp+03T!wO$!wf&!$[:03!$[::3!$[:O3Z!v4=[!v4=[!v4:[!v43!s]1\!sx=\!sx:\!sx/!w+A!$Za%3!$Za83!$Za53Zp+03X!vm$!w+&!$Za03!$Za:3!$ZaO3^!uo=_!uo:_!uo1!s[1`!s[:`!s[,!vJA!$Z>%3!$Z>83!$Z>53^!vc$!v3$!vJ&!$Z>03!$Z>:3!$Z>O3b!uR:c!uR,g01RbS4vg01SCS4wg01TLS4x!%KS$3bg01USS4y!tK$g01VXS4z!%;M$W5S4{Q1Cp,1SQ!s0$!%^y+!s5&>p+03a!s6,8!s62v!s/%!%HV$!s1%!wA%!s1'^!s1,]!s1,\!sf&1U!s:,[!s1,Z!sE&3k!sN2Q1UQ3;Q1!%':$3O3S4|!s/%!s$7g01WUS4}!s0$X]S4~!%\E-50g01YkS51O4S52O3S53g01[0S54Q1vg01\9g01\kS55g01^4S56Q!%yR9!s%ppO1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5Xg01_=S5Y!{c+1S5ZO2S5[Q!vK/!sT%\O1S5]O1S5^O1S5_O4S5!y@$4wQ!w9'`FQ5YQ1UO1!s-'O4S5a!sL2a8S5bQ5YQ4[O1S5cQ56Q!tj%dO4S5e!sU/Q5bQ55!s%$6Q!uZ%fg01ajQ5d!%V^$2Q5YQ30O1S5gO2S5h!sS$fQ!s4%iO4S5j!sx%g01c3Q5fQ2YQ2l!sw$!vD$kO4S5lQ3;Q4wO1O3S5mO3S5nO3S5oO3S5pp!#De$Zg01d<S5qQ52Q5[O2Q!s1&_O2O2eQ!}m,!s<$`O4eQ4v!uB$3Q5aQ5oQ3R!{n%O2!~p$C!sh'!vL&2S5rQ5rO3!ss4a!ss1eQ5nQ3:Q39p-0!|{$;Q3<O1Q!%^]%Q3?Q!%^I+eAS5s!%\9+CQ3D!s%$Eg01eeS5t!sB:fIS5u!sB7f3O6S5vQ3A!sD7Q3F!ta$Ig01fmS5w!%]}%1YO2O4Q3PO7O7S5xQ2dQ3DO1!smCQ!sh+4[!sh,8Q3QQ3U!%]T$!%]H$!%]?$pB012;i2?4__p!%]E$?!vD&1Df1Q1Tf0!&v`%S5yQ1Tf1!t#$!#7|,;!s+$?f!%d8%p+03`O2S5z!s0$p+03PO!%cI$<!%]G&T!x9'd!y-,c!y-8e!x91jQ5m!x90!s%/4{Q3<g01gTg01h@S5!#7_$iO2S5|g01hiS5}g01iUS5~!yf$|Q!sJ&kO2S60O3g01j>S61!uf$62!sy%Q!s/P5}Q!t+&!t%%mO2S63!s:1lO2S64!s:&60!s='!%qr$O2S65O3S66O3O3Q61O!t2-!zy&!#8N2Q!%fh+jjS67!s~$7!#;B$kHS68!yG$f2Q!%g'$4O2S69O4f1Q!sR-!s+&!sI%5O2S6:f5Q!sb&O4f3!s2-!s>-S6;O4S6<!|R'Q!|M<kfS6=!z|9!{;@!%g:$!%h$$`O2S6>!s4'!u?$?O3S6@Q5wg01lJS6A!sU-HO2S6B!%gt&]O2S6CO3S6D!|$&!tHA6BQ5wQ6>!}?,6E!}?+!u]9Q!uX^!%il&1!'3{71Q!&d9&!$g+,6FO2S6GO3S6H!tz$!uOO3I!uO-I!uOw!tc&>!tcI@!tc4J!tcC!#758!w4B!w'%UO2S6K!tA$!yB%!&sF%2S6L!t~'!#7x97O6S6MO7!tlC!ueAKg01lmS6NQ6?!t?&S6O!#87IN!u/$!%pB/g01mTS6P!t'$Lg01n7S6Q!sB$O!'Dw&3!yN$!#3:%MO3S6R!#8r'!s$'!#8zB@4__x!#I>$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$C!#9R0!s%-!%gC$1]f4!%q9$jf3!}`&SO2Q1Tf3f4O2O2!sO,1Q6F!sP%4!sP&T!sP%!$H$$!sP-2!sP$S6Uf6!sH$Q1]f6f4O2f!#V'+TQ1U!s9$8O!%x2%f6O2S6V!sV&5Q30O!%qg&5Q3bf6!&qi%2<O2S6W!sp$3!#LK%!#;]%!s+;!#;u&@!s+$A!s+$B!s+$C!#<5,!#Jx$1YO2!%l&,2s!&Ci+3!&%t'Zp!&,a%2ep+03Pp,4HPBLO;!#<`9i!#<`+h!#<`7j!#<`0!#Cr'g01nZ!sP+!&,l,3aO1!s0,p+025Q!%sz$!sE,1!%uW&!s9%bO1f0O!yK%>Q!%zd&!#Bv=!#A+C3L!#3?+!z~A!tZ+f0!tR%!%vp$!th&cO1O1!vY03t!u]/!xf$3bQ2Qg01oeQ2lO!#>k%XO2g020E!sT-6X!uRH!#51m!#4~%!v$'S6Y!#D^L29O2S6Z!sa+[!#56-!tZ9!t,F6NQ!#42/:O1O3!#80'!#3sB!ws$!}Z'0O2S6\!#Ei$!t{%]!}y/1O2S6^Q1Zf1!&|A,:!wf%!#F00!x]/p+036O2!xb/O3O6O8Q1bQ3=!&p0$6_Q6_!#Z,&?Q6_O1g020h!{v&cQ3{Q1]Q5qQ!#V}$eQ4zQ!#Ei$!#VsDb!#Vs1b!#VsBa!s1,_!s1,!#V~4!#Vs/\!s1,[Q!#VJ>Q4}O3Q50Q51O4S6`Q5fO2Q2YO2O1Q2lO4g021iS6aQ6_f0O2!#ZO%Cg022Kf0O1Q5qQ6`Q5kO2O3O2i2D2bs!x>$D!#3v5lO4eg023H!#3x$O2O6!s$'g023iS6b!sV/!#RN%`Q5pO3O4S6ceQ6cg0251Q4w!t',cQ6`O3!sU'l!s/'!#R=%Q!#S@+!#Sx'`!#R4+!s$'S6df0O4Q!tQ+cQ6`Q6dO4S6eeQ6eg026@S6f!#]I/!%#9$S6g!%#<<3fQ4DO2S6hQ4EO3S6i!sG6GO2S6j!$fm-S6k!sN6IO2S6lQ4LO3S6m!sG6MO2S6nQ4NO3S6o!sG6PO2S6pQ4SO3S6q!sG6UO2S6r!$>U+S6s!sL6WO2S6tQ4XO3S6u!sG6ZO2S6vQ4\O3S6w!sG6^O2S6xQ4_O3S6y!sG6aO2S6zQ4cO3S6{!sG6eO2S6|Q4fO3S6}!sG6gO2S6~Q4iO3S70!sG6kO2S71Q4lO3S72!sG6nO2S73Q4pO3S74!sG6rO2S75Q4sO3S76!sG6tO2S77Q4uO3S78!sG53zO2S79!%?5$3`!w8$7:!sN6}O2S7;!#4+$p!#f_$!#er&!s[%<!tL60O2S7=!t'&_!sN%>!sN64O2S7?!t',^!t'3@!s[66O2S7A!t'&^!sN%B!sN68O2S7C!sN&]!sN%D!sN6:O2S7E!sN&\!sN%FQ39O2S7GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2foQ6fQ6iQ7\fk!s1$kQ7[fg!s1$mQ7Zfc!s1$oQ7Yf_!s1$qQ7Xf[!s1$sQ7WfW!s1$uQ7VfS!s1$wQ7UfO!s1$yQ7TfK!s1${Q7SfG!s1$}Q7RfCQ6fQ70Q7Qf?!s1$2Q7Pf;!s1$4Q7Of7!s1$6Q7Nf3!s1$8Q7Mf2!s1$:Q7Lp+01L!s4$<Q7Kp+01H!s4$>Q7Jp+01D!s4$@Q7Ip+01@!s4$BQ7Hf{!s1$DQ7Gfw!s1$FQ39fsQ1jO4!s$Q!xG,6gQ3{!#;o+f!#;oNc!#;o1c!#;oBb!s1,!#ko,!#;z4!#;o/!#l'0!#;oK7]Q5f!%[|26h!ud&7]Q56Q5RO1S7^!sL4j!sL1SO1S7_!sL4l!sL-!#f5$YQ4KO1O2S7`!sT4n!sT62W!sT%a!sT4p!sT-YQ4!tv$b!sL4r!sL0!#e\$!sI2t!sI-i!sD4v!sD-c!sD4x!t,029O1S7!sL5z!ty1bO1S7d!sL4|!sr1[O1S7e!sL4~!sr1hO1S7!x3471!um1_O1S7g!sL43!sr1oO1S7h!sL45!sr1YO1S7!vF477!y#02hQ5^O1S7jO1S7k!sT49!sT-!v$4!#8m$!xw,6Q5TO1Q5ZO2S7l!sT4=!tH05VO1S7m!sL4?!sL-[!sD4A!sD-X!sD4C!t01]O1S7n!sL4E!sL-!{q'39O2!s$QS7oeQ7oeg026[Q7]!#3y%{g027dS7p!#F5$8DS7qO2S7rg029MS7sQ1CQ7qQ1_Q5fO4Q4{Q7rQ!s=+4CQ7^!s=6FQ7_!s=6HQ7`!s=529Q7a!sT6OQ7b!s=6T!#s++!sB4VQ5i!s=6YQ5c!s=6]Q7!s=7`Q7d!s=6dQ7e!s=6bQ7!v77jQ7g!s=6mQ7h!s=6qQ7!u-62<Q7k!s=53yQ5!to63|Q7l!s=51YQ7m!tA63Q5[!s=65Q5X!s=67Q7n!s=69Q5_O4Q3;Q7rO1!#8o<!s$9S7tO3S7ueQ7uQ6fQ1DQ2?Q1Zp,!'LL5!s%~!s%I[O1!s$~1S7vO1S7wO2S7x!#T|%DQ2HQ!&g&-!sE%yO2S7z!sH&!&XF%>p+03d!#:s${!sZ$!s8'!s[&|O2S7}!s[18!s[-~!s[$!s8'Q4OO2S80O2S81!s[1vO2S8!'UD$v!t&%83O2S8!#@i$DQ3h!x1$!&M{&!v^+!%U&$2Q32!uo285O2S86O2S87!t9/!#@g$2S88Q1Z!s3$Q!sQ%9O2S8:!sQ3aO2S8;!sQ&a!#Xf$8<O2S8=!sQ&5z!sD&`Q1\O2S8>O2S8?!so3_O2S8@!sQ&_!u;04!u2+S8AO2S8BO2S8C!v?01UO2S8D!&C2%!t7%EO2S8F!t73^O2S8G!t7&^Q!sx%HO2S8I!sQ3]O2S8J!sQ&]Q1!tr$KO2S8L!tK03kO2S8MQ1ZQ3k!wd&NO2S8O!sM&!tg+!t<%PO2S8Q!s?$!'X`129mS8RQ1CQ2iQ4}Q1UO4S8SO2S8TQ1ZQ8!}Y'7v!v-%!um$VO2S8W!ta0!sk&!#wy$!sp,XO2S8Y!sp$XQ!sc%ZO2S8[!sc7j!s^,!vn$]!s^$\!s^&!vf$_!s^7k!s^,`O2S8a!s^$`!s^&bO2S8c!s^7l!s^,dO2S8e!s^$d!s^&fO2S8g!s^7m!s^,hO2S8i!s^$h!s^&jO2S8k!s^7n!s^,lO2S8m!s^$l!s^&nO2S8o!s^7o!s^,pO2S8q!s^$p!s^&rO2S8s!s^7p!s^,tO2S8u!s^$t!s^&!~@$w!s^657!s^,xO2S8y!s^$x!s^&zO2S8{!s^78!s^,|O2S8}!s^$|!s^&~O2S90!s^79!s^+91O2S92Q1ZQ91!s^%93O2S94!s^7:!s^,5O2S96!s^$5!s^&7O2S98!s^7;!s^,9O2S9:!s^$9!s^&;O2S9<!#Sy$9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9!tX$VO2S9WO2S9XO2Q6fQ2?Q7x!$1QI!#k,Q6YQ5vO7S9Y!#i{'6Y!#h}B!#u:$S9Z!$/i'Q6\f!x2$[Q6^!$/[4S9\!$/^%!%pl$6FO2!&cF$9]!#r@%30!$/d1!uex!$3fB!#}_%!#l8,!&<2$S9^!#mG&9_O7S9`!$3oK6!&kX&7wO2S9a!sn+b!w,I!$3m0!&j+$!v^+O2S9c!#lz$7w!$3u92?!w%:O4Q6fQ7zQ9X!y|$HQ7y!#r$%9ZQ!wy$2!'?e,+02l!wj:!s%%Q1!$3l2!$2D+60!s/'5Q5|O3S9dO3S9eQ6!yM$f!sV&9f!$1q-!x^+!$1-4!up$gf4!$0z,!$1[669!sI0!$1Q-!s>-O4!yeC!$-l\6>Q6GO3S9h!yp$A!s:$?Q6CO3S9i!$+_H?!$,4/S9j!$&qD!{f;!$'o86O6!tQG!{k-k!tQ\6M!$2CJ!$-,$7O2S9lO3!tO0!uws8O6S9m!tgA!x0%!tQN!#zaB6NQ9l!vp+n!su+9b!$,{J!$,s$!$,k$!$,c$!#3:$i2E4__p!$-;$Ei2F4__p!$#n$F!}e9!$+y'3!$,K'2!$,K$9o!$,K$2f!$W\&f5Q1Tf3!#4/%Q1Df7!sc&!sJ$!s>-!&}O$]f6!$,v$9p!sB+ZQ1Uf5!s0$f5!#4j0!$,&T?!s+$E!s+$Ff0Q2?Q2HQ3^!&[1,!'1^$!#4y+1^p+020!%QS&30!$,#&<!#5x5}Q9W!s/${Q7|!#5x11T!#NK%f!'Kx'2!s8-+034!#63?!$C#:!$AW3pO2S9q!#6D&4Q9eO!$A-1!sX25!|H$r!sX,!su0jO2S9sQ!#7,$t!sq+S9u!#71&u!s}3!tL+!si&oO2S9v!s:1nO2S9w!tk&!tm:!sn+!sc+!$D#'64!t`&x!sf5!t_6r!so39wQ!uC%!tI;!sO/x!sM,!$D^A!#9P6!#9V&!$D%-2!$D%8f1Q6;!#9[D!#36E!$>a+!#4&d!#6^%9O2S9y!s}J!#;N_9lO3S9zQ5wQ!#;@+9jO7S9{!tG}9y!#<o%|!tG1!#;6F!v5'O7S9}!#;6\!#;tF!uWW!uI%!#>W,~!sVBz!uL3:0!uLZ!#;sCz!#=F~f9O6S:1!v<G!tQ|:O6S:2!#IuC5w!#={+!tQ-!#=z-!#>&_!$D_&B012E!#=x$i2G4__p!$E5$G!#9`>!#<u$4O2S:3Q:3!#>D+6f3O2Q!$D^+6O2O2S:4!sH&9pQ3jf5!#>_$:5!sL%5f6O2S:!s'$7!#><&f6!#>1&!t&+8Q6FO2!+_^%Q1]f9f6!$E,$O2S:8Q1Df<!s@&:f7O2S:9!#?9,>!sA'!#Ls-Q1Df@Q1Tf8f!+=A%Zf9!#?<H!#?TTC!#?Z4!s+$G!$Zy&!#>=+O2!#?r'!$Ex,!#?{1!#>j,!'LV$Zp+01]!#@30h!#@8,+034OB!#@6481Q9VQ6fQ7~Q80!#@658!t8&Q29O2!s5,p+039!#T+~!#T+,!$Ae/!|JC!#SA'4O!$`2K!{u&!#S;,!$A5$Zf!#im$!#S%7!w}&8!w}-!v;>!w4&4Q9U!s/$2Q83!$_T@!#Rf,3!#Bn29sQ65!#@A>w!sX'0Q5|!sM+S::!sP&!s/S!#@z9S:;!#@}+<!#@:e!$K/+!#;AB!$[sDI!#7bY!yxA!$^+$aO2Q5wQ!$Wt+!$WYF!$YiD!$WIJ!$KR%!#RT&6LO3S:<!{T+!#8mi!#8J:0!#7@-5!#8D15!#7_,6UQ!#87+2O!$Ul+3a!$Ul'!$WI+!#81$8!#81'8f6O2!$WF%!tG%7O2S:=!}0&1]f6f7O2!#7VK!$UvF3g!$Ul6!'7K'!$Up/!#6l'1o!#6l$!#Ot6!#NxD!~T;!#NO%:O2!s7%g02:IS:>!s1%;2Q1CQ2[O2S:?Q9rO!#3&&!sG$Q:?Q9qO!#3>-!$6k'!~h&@!t>:9!t>'!s7'8!s7+9w!#3|7!sq+!s/J!#MNO9!$jw'6O2S:A!$jw?8O2f8!#Me93!sJ&!yZ$B!#`NF!~}X!#K~$LQ!$aa$!$UT%!wl$CQ9l!u^$5wQ3M!#3>&:2!#5B~!#5B`!$f@/!+z`%2S:!$i}H!v$%:D!$k>,!sf&EO3!#]]/!#H3r;O6S:F!uQBB!#I^Q!$jM[!ts:<O6S:G!tsB@!#KS~f=O6Q9_!s|\!yQMWO2S:H!yLH:HQ5wQ!yy+!w^F!#;xI:<!z2$a!#;j5!#;r`i2H4__x6!s4$Hi2I4__x!'d#$Ii2J4__x8!s4$J!#<D%B!#N3+!s+$G!#8kG!#z6%]f1Q3bQ2[!#e/%30!#<528f5!#ea$6!#N$%I!#<o$6!#MC$!#=0+3jf7!sI$!sF%7!$k}2!#e?$!$k_$!}t+!#O;$Q1Df=Q1Tf9!#Ng35!#f4$:Jf!'ex&]f<f9O2!#>W%!#N3%Q1]f=f:!#NK/B!s>&7!si&K!sB,Q!+||%f:!#>L,=!to+:f;O2!#Ny`!#>aHH!s+$I!s+$J!#>s$!s+$!#O92!#O#'3v!#gg-3e!#?;/!'[m%!$50$!#?I2\!#?I0n!#O<:T!#?]&F!#K557Q9TQ6fQ3hQ86!#OC13i!'Qc%3Hmc!#wJL!s%%!#In-!#cm::f6!%$X,:L!#vT/2!#w'A:A!sd1M!s5/!#w:-!#=^[9m!#50XLQ!$lE'3eO2S:N!#=b'1!#4`G!#d=^:DO3S:OQ!#xe'9l!#xe$:P!#6^G9l!#a4/!#bA~!t`P!#b>,!#:,Y!#_=C!#MC&:EO3S:QQ6N!#N}+!u~\!#dlB!wq%!uTN!#<DB6N!#;d+!#;@H!#Xb-85!#Xb'S:R!#P7iH!#:w5!#:n>Df!$f6$Tf1!|P$!#O'$Q:4Q!#a9$;!#7|%!'``,!#Ol%:8Q:=Q1Zf6!u@$!#7{o!#x^23hQ3uQ3s!#_j<!#7e-!#7X:!#O{'?!#7D5:Q9S!s/$8Q89!#_a3!#8~&mc!%O3$ep+03T!#xfR!s%%!#[e;3Q!%:i4!#uO4!#\f-5|O3S:S!#PX,T!#OA&!s/R!#v>Z:Af7!$0b8!#9LDB!sa05!#9Iq:1!#9IW:DQ5wQ!#9>,2!#30F!#uVD!#t,[!#MTB!#RD'!#O2&!#I#M!#sD[!#MDB!#pF$!#7yM!$/d,!#5b0!#5deI!#5j5B!#IcIDf!$Qk$Tf2!#5v$8!#H107f4O2!#_?,7!sE-:KQ!#Ig+!+AY&f<!#6P%4!#T5-U!#`9/1]f9!#_g$:!#I-$:9!#o}&Df?Q:6!#HE'9!s0$f7!#7%N!#H+T!#p9=p+03eO2!#7HT3e!#7M<!#Gp-!#p56=Q9R!s/$;Q8<!#7R7cQ1Y!#7P$!t:$S!#p'px!#>'N!%30'!#o_O5y!%1W%9!#oX988!uT;!vC&?Q9QQ6fQ5zQ8>!vC3Zp!$|3$\!vC%bp+03R!$HN~!$HNJ!#AW-1\!#AW,V!#3J,:V!$G`UZf0!,Kw'Zf1!ur%!vx7!{>+b!v;=!w&&CQ9P!s/$@Q8Bp+03O!w/&!#>4C60Q:S!#=L'W!#<w&!s/O!#?$7!#>b'!#gC7W!#sB<X!#>%=:L!#=c/6!sC'9!#On-!#=|3:M!$H=/!sQ0S:Y!yWC!#<Af!#:~D!zKA!#^q$^O2S:Z!zV-_!zV+!t,`!#Lf$:Z!srJ!#;i,!#K&LA!|Q-[!#<DjQ!{E5!#t1,1O2Q!$Db+5O2O2S:\!#;Z&JQ!%Ku+!sB&]!$,k'!,cY$!#<G%3!#]x&S:^!#K-$!,VI$ZQ:U!sO$6V!#KE%A!#KElf0!#:`0+03_!%Jq1a!#:R/!#:M$Op!%Jr-<!#315FQ9O!s/$DQ8Eg02;[S:_!v[$Tg02<I!s1+=>O3S:`!$]>$:aQ3Rg02=cg02>IO2S:bO4S:c!sq$IQ9N!s/$GQ8H!#;N7`Q1a!#4t$`p+03N!#81~!#81M!%f<+a!%f<,!#8-+[!$XhVf0!,`n'Zf1!y+1!#8--!%eG,N!#7|7LQ9M!s/$JQ8K!#7w;!#60,!#4{~!#4{l!#rb$Z!#JF'!$'eK!#XUB5w!#4sW6Y!#4>}:\Q:]Q:^!#H;%!&[K,f3!#3j%!#3K+T!%Wr%!#3K}a!#3K1_!#3K5Pp+03Q!#3K7p+03M!z]&OQ9L!s/$MQ8N!}yy!x`ACQ!%SB-Q5v!#^<J!yB%!%hF%I!#dZ%d!#GEV!$-8%]f0O2f!+J1%1UQ3jf1!#px%e!~\:!#7u+Hsp!#5e~!#5eP!#yO6!#>{@d!#vB1!#6/W!$Z++:e!$gg<3^!vR<!zR&QQ9K!#:|&PQ:aQ:b!#;>+JQ!#:N%WQ9I!s/$TQ8VQ!#;E&Q:`Q8SO4!sZ,[Q9H!s/$YQ8Z!sN1X!sN/_Q9G!s/$]Q8^!sN1\!sN/cQ9F!s/$aQ8b!sN1`!sN/gQ9E!s/$eQ8f!sN1d!sN/kQ9D!s/$iQ8j!sN1h!sN/oQ9C!s/$mQ8n!sN1l!sN/sQ9B!s/$qQ8r!sN1p!sN/wQ9A!s/$uQ8v!sN1t!sN/{Q9@!s/$yQ8z!sN1x!sN-90Q9?!sN$}Q8~!sN1|!sN/4Q9>!s/$2Q93!sN091!sN/8Q9=!s/$6Q97!sN15!sN/<Q39!s/$:Q9;!sN19!sN'!%GbT!s$/!$xL-g02>oS:f!%Gp%g!%GpNd!%Gp1d!%GpB!%\l8!%G{4Q!%Gp-!%]$0!%GpK:gQ5NO2S:h!}y&h!}y$O2!${B/:fQ:gQ5OO2S:i!sO&i!sO>PO2S:j!sO&j!sO>QO2S:k!sO&k!$Hq$!sO8RO2S:l!sO&l!sx>SO2S:m!sO&m!#p/$!sO8TO2S:n!sO&n!sO>UO2S:o!sO&o!,fF6!sO&VO2S:p!sO&p!#V#'!sO5WO2S:q!sO&q!#Mw$!sO8\O2S:r!sO&r!sx>]O2S:s!sO&s!sx>^O2S:t!sO&t!#Q=$!sO77jO2S:u!sO&u!w7=2hQ7jO1S:vO2S:w!sW&w!tQ=2hQ:vO1S:xO2S:y!sW&y!uS=2hQ:xO1S:zO2S:{!sW&{Q8U!sW>zO1S:|O2S:}!sW&}!sWA|O1S:~O2S;0!sW%;0!sWA~O1S;1O2S;2!sW&2!sW@;1O1S;3O2S;4!sW&4!sWA3O1S;5O2S;!#f'%;6!sWA5O1S;7O2S;!%v]%;8!sWA7O1S;9O2S;:!sW&:!sWA9O1S;;O2S;<!sW&<!sWA;O1S;=O2S;!-'S$Q;>!sWA=O1S;?O2S;@!sW&@!sWA?O1S;AO2S;B!sW&B!sWAAO1S;CO2S;!+s/%;D!sWACO1S;EO2S;F!sW&F!sW'!%M<T!s$/S;GeQ;Geg02@4Q:gQ4{Q7pg02A>S;HQ1!ts$IQ7sQ!s4$Q5NQ7wO4S;JQ4{Q!s@0O!s@&K!s@4P!s@&L!s@4QQ4OO4S;M!s@4R!sZ&N!s@4SQ85O4S;O!s@4T!s@&P!s@4UQ29O4S;Q!s@4VQ1\O4S;R!s@4WQ8AO4S;S!s@4\!sZ&T!s@4]!sZ&U!s@4^Q1_O4S;V!s@37j!u`&W!s@3:v!st&X!s@4x!tP&Y!s@4zQ8UO4S;Z!s@4|!s@&[!s@4~!s@&\!s@3;1!s@&]!s@43!s@&^!s@45!s@&_!s@47!s@&`!s@49!s@&a!s@4;!s@&b!s@4=!s@&c!s@4?!s@&d!s@4A!s@&e!s@4C!s@&f!s@4E!s@&gQ3;Q;IO1S;h!#@j<!s$ES;iO2S;jeQ;jQ6fQ1!%{:+Q!&NG,Q2if0O4S;!#@&%;k!#:>%S;lpB!,LD$D!sc=!%E`$!sh%!#?r%;m!sh+n!sh%S;o!sk@j!sf%!#?7%;!#?7&S;q!sf'r!%>g$;sO2!$U[$A]S;tQ2}f0O2Q;lepB0123Q6fQ;oQ;s!vp$tg02C6!+y0%!sO%n!sO/r!#]A%;tQ!+yW'!sM%q!sM'!#G~&!u52g02DUS;u!#GK%i!#GKNf!#GK1f!#GKBeQ!#GV6!%hS,!#Ga%Q!#GK-!#Gj0!#GKK;v!x~%3S;!#@o%;w!wT&!x{9;uQ;v!xu-3S;x!s_&x!s_Gj!sZ%!#AS%;y!sZ1!#9k&S;zeQ;zeg02E[!w;&h!w;Oe!w;2e!w;Cd!w0?!w#-!w;0!%lq0!w;KQ!~h22iQ1\!s=6!%O[%!sB8j!s=%!#38'2S;{eQ;{Q6fg02Fe!&#O%gQ;vQ7sg02GnS;|Q1sg02I5!&SX%!%V`12U!%VV,;}O3S;~Q1vO4S<0O4S<1!#QN%!x>%2ZO!#nK%!wR$;}O2!&/V,;O1O2S<2O2!#[}a!%G_,!#^{E!&F@12YO2!&2E+!#[JN9[!u]&1]f1!sn%!#[C8!%H/+2!#^mo!%G$K!uh1;}O2!$_^$!%H3+<!uyZc!xM%f1!xK%<!uy;!%G#+2!#^<3!~]+!&4E$;vQ5fO2S<3!vr&!t1%Q<3!t2,O2eg02J<S<4Q;vQ;~O2eQ1sp-0g02KBQ!{,$Q<0O3g02K_!{P-g02Ld!sF-S<5O4Q!sm%<5O2n010!s#$20101eQ<1eQ1jO4g02MA!|@/4{Q7p!so%O2S<6Q<0Q3;Q<6O1O3S<7O4S<8eQ<8g02NKp,2fxQ1Fg02OXS<9Q5L!~v$sQ1v!s/?3;Q1s!$#S+S<:!sB$?Q7qO1Q6aQ7qQ5k!%6<$!s<&!tN%;Q7tQ;iQ<7p+03j!#43%!#5hAg!#5h1g!#5hBf!s1,!#5s,!#:04!#5h/!#6/0!#5h=S<<Q4}!#5i$Q1i!&m$%hQ1lg02PfQ5YQ1mO1S<=Q4{!v$$6!%^B%!s4%k!s/&7k!sF-k!sF,6Q2l!s4,!&ch%!s4&i!s/'c!sT-p!sb/57!s4,f!t8'^!s/'_!s/'`!s/'l!s/'m!s/'a!s/'b!s|-@!t20A!s4+7g!s/'h!s/'!tr+d!s/'!sA'5[!sJ'n!s8'!t_+!uG'7!s\'7e!s/'fQ3;!yZ%3!s$aS<>Q3;g02R0S<?O1Q:zQ!#:=$!#N{'!#Nj'!#NY'!#NH'!#N7'!#M~'!#Mm'!#M\'!#MK'!#M:'!#M%'!#Lp'!#L_'!#LN'!#L='!#L+'!#Ks'!#Kb'!#KQ'!#K@'!#K/'!#Jv'!#Je'!#JT'!#JC'!#J2'!#Iy'!#Ih'!#IW';g!s/&!#=v-8U!#=v<!sB8j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=857!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=%!#Qc`!s$c!td$|Q;~Q3;Q;|!&'^$;!#=L%;|O2O1!s@'Q4{Q7p!s%'q!#\j$<@Q;HO2S<AQ7qO2S<BQ7sQ!s4$!s/$@Q;HQ7s!sV%!#GU$O4Q2lO4Q5kO4Q3;Q<!,'2$9S<CQ6dQ3R!#]w$S7S<DQ3=!&I:$2S<E!sw$!s9+Q!sU$O4S<FO2Q1rQ<Eg02TAQ1FQ!#>z$3SQ<:Q<;g02UCQ1i!#>+$g02VPQ1CQ<<O2Q<7O5Q!&JG&8Q<FO3dQ3Tg02W0S<GQ16f0O1Q16f1!-2-$1rQ16f2O1f1f0O!&MB+WNS<Hf3f2O2Q!s/$1O2O3S<I!#Cq$!sN%Q<H!-pa$!s/%!&N++6f3O1!sA$!'&?%S<JQ<I!sB&4O1!t$$!sB&g02X8f2!tO%f0n20!#Bn&12!s-%0i2K2b!%YM$Ki2L2b!&rj$Li2M1n!s1$MS<KQ!uW4<!$n`$K!s+$L!s+$MS<Lf0Q1<Q1kQ3{Q1iO1S<M!&wu&iO!&wu&<H!sK%!uT$Q1<Q<MO2O3dO4i2N1HpB212N!-{$$!u1$L!'-[-g02X\S<N!#QZ%k!#QZNh!#Bp1h!#BpBg!s1,!#Uz,!#B{4!#Bp/!#R+0!#UoK<Og02YbQ<CO1S<P!yJ%DQ1q!vT$sQ!-w2$2Zgg02\0Q7tg02]9O2Q<P!#IN$vO3S<Q!&6F%!'0\'m!'0\4!vd%^=S<R!#HR%iQ<OQ<CO4!'2Y4k!#DW%i!'2Y2!&7M$!u+$_B!u+&SO2O1g02`ES<TQ<O!s_$g02aM!sG&UO3!'32%!#Vu$!yx$1O!'7Q0!xK+l!xKOi!xK2i!xKCh!s1,f!xV?!xK0!#H\0!xKMVQ!xA0!wn5n!wn8Q!wi+jQ<V!wi:l!wi&j!wi:VQ!w_%Q<TQ<V!ss&!wP9!'8U@m!t7&k!'8U8k!'8U5ip+03g!w&%!&P\$e!$:Y+!tY$!'8U:o!'8UD!yD1n!yDOk!yD2k!yDCj!yO8g!yZ4!yD0!yc1!yDMW!yDB40!yDBlQ<W!yD:!+E~%3l!yD:W!yD/W!ss&!yD3!w?0o!w?Ol!w?2l!w?Ck!s1,i!wJ?!w?0!~/1!w?MXQ<Pf1!w?6x!#=?$!wE&1!wEBmQ<X!wE:!,\o%3!,\o1!&K1&<X!wE/X!ss&!wE1!}[@41!t/&o!}[9o!}[6m!w-$p!#3I$!}[$i!}[1n!}[:43!}[D!y<'41!y<On!y<2n!y<Cm!yG8j!yR4!y<0!y[1!#gtK<Pf3!y986!y9-4!y9A40!v5&2!v5Oo!v52o!v5Cn!s1,l!v@?!v50!|u1!|KMY!{Y94!+GK%4!+GK14!{Y'Y!{Y/Y!sP%!{Y4!w347!w3-5!w3B1!w3&3!w3N40!w31!s6/!w39o!s1,m!w>?!w30!za1!w3MZ!w3:!,gL%4!,gL1!&V}&<Z!w3/Z!sP%!w30!#3d@5!t,&3!#3d7!s=&!#3d/41!v:$!zL%!#3d$m!#3d/42!#3d:!xQ$S<[!#>D@!y,19!#ML$[!x|>4!x|&6!x|O3!x|23!x|B42!s1,0!y:8n!x|6!yN1!x|M\!x|:!+Fj%4!+Fj18!x|'\!x|/\!sP%!x|2!vW-5!vW&7!vWO4!vW24!vWC3!s1,1!vb?!vW0n!vb0!vWM]!vW:!,np%4!,np1!&_X&<]!vW/]!sP%!vW-!|SA9!t'&7!|S97!|S65!v8$p!#6L$!t>$1!|S16!|S;;!#=9D!xN'7!xN&9!xNO6!xN26!xNC5!xY82!xd4!xN/!xm2!#=AL!xK8!+E^%4!+E^1<!xK&!u{%:!u{O7!u{27!u{C6!s1,4!v-?!u{0!{u1!{KM^!zk/^!up%!zk0!v?3!,uK%4!,u4$S<_!vB+=Q3{!#s-%`!sH,O3S<af0!$1I&!su$!s[3!vw+;!vwO8!vw28!vwC7!s1,5!w&?!vw0!z;1!vwMbQ<=!vw+b!v-%3;Q<!,d`%!v|:<!v|&:!z=1>Q!vq%!s=%!}h'ef0O1Q<aQ<KQ!#_F'nQ<`!#_>&m!#_>2n!#_>+`!#_>%!#_9$!~x'!/Ut$mQ1jg02bQ!s4%O2dO3Q<`O3Q3XQ1=Q<`!sS$!u33!+EZ%4!+EC$S<c!u6+@!#4X$!+E\&i2O1b!y$$Of1Q1nf0O6!su5=!su&;!v&1?!#5a%!s=%O3g02c4!#6P=?!sm&=!#6P8=!#6P5;!wu$p!~e%]p!#6v$!%40'<d!uB$!#6S:A!#6S>f@Q6f!{l'!v>-!t[&!+Hu1@p+04:!tV$!tS&!t[$!$lP,S<e!u#$O6S<f!t^1xfB!#G,,!+I%5S<gO2f0Q6fQ<fQ<gQ6f!,rQ7f@O5S<h!tb$!t%'@!',f$<i!'&d$48!$%C$j!sK3}O2S<!#fq$!u1$!+B?,!sX%l!sX240O2S<m!s}&7!sK%n!sK34O2S<oQ3{Q<e!sI%p!sI36O2S<q!tH%Q3!%\l%!ty%2!tK'r!sX0;O2S<sQ3{!#3V%;O1O1S<tO3S<uO2S<vO2S<wO2S<xO2S<y!&Vo$!si/BO2S<z!'7J9f@!'7G$<{!'7G$<|!sD3GO2S<}!'7D/<~!sK3IO2S=0!'7A$=1!sD3MO2S=!+a]$S=!tM4PO2S=4!'7;$=5!sD3UO2S=6Q!'78+=7!sI3WO2S=8!'75$=9!sD3ZO2S=:!'72$=;!sD3^O2S=<!'7/$==!sD3aO2S=>!'7+$=?!sD3eO2S=@!'7%$=A!sD3gO2S=B!'6~$=C!sD3kO2S=D!'6{$=E!sD3nO2S=F!'6x$=G!sD3rO2S=H!'6u$=I!sA0tO2S=J!'6o$=KO2S=LO2S=!wG$NO2S=OO2S=!w8$QO2S=RO2S=SO2S=TO2S=!w3$VO2S=!vr$XO2S=YO2!#6`%!}k%>!,>G$1!-B-$=f0!yp-!#6=$p+01HQ<zf8Q4BQ3R!#l|$Q4BQ4{Q1qQ4;!s/'6Q3;Q1!$,I%S=Z!#`;$O6!~]$|Q=Y!tH3D!tH14E!tB/DQ<{f8Q4D!tB-DQ!s|2~Q=X!s|3G!uF5!{Q&!t',@Q<}f8Q4G!t'-G!t'2=1Q=W!t'3I!u%2L!s|'f{Q=0f8Q4I!sy-I!sy33Q=V!sy3M!sy2N!sy+wQ=2f8Q4M!sy-M!sy35Q=U!sy3P!sy2S!sy+sQ=4f8Q4P!sy-P!sy37Q=T!sy3U!vt3!}x&!s~&oQ=6f8Q4U!s~-U!s~39Q=S!s~3W!ty2X!sy+kQ=8f8Q4W!sy-W!sy3;Q=R!sy3Z!sy2\!sy+gQ=:f8Q4Z!sy-Z!sy3=Q=Q!sy3^!sy2_!sy+cQ=<f8Q4^!sy-^!sy3?Q=P!sy3a!sy2c!sy+_Q=>f8Q4a!sy-a!sy3AQ=O!sy3e!sy2f!sy+[Q=@f8Q4e!sy-e!sy3CQ=N!sy3g!sy2i!sy+WQ=Bf8Q4g!sy-g!sy3EQ=M!sy3k!sy2l!sy+SQ=Df8Q4k!sy-k!sy3GQ=L!sy3n!sy2p!sy+OQ=Ff8Q4n!sy-n!sy3IQ=K!sy3r!sy2s!sy+KQ=Hf8Q4r!sy-r!sy/!sp2t!sp2u!sp+JQ=Jf8Q4t!sp-t!sp-O!$w>B<heQ6fQ<jQ<y!tE23z!#5]3+049!#5]0dQ<if8Q3z!tO,3z!#6b2lQ<x!t'3}!~l5]p!#GX$!#B[-!t8,`Q<kf8Q3}!t8-}!t83nQ<w!v\30!u=78!t'1\Q<mf8Q40!vf-0!t'3pQ<v!t'34!u=4<d!t%1XQ<of8Q44!t%-4!t%3rQ<ug02cNS=[Q1=Q!#DC$!#Q%'>!#Q%N;!#Q%1;!#Q%B:!s1,8!s1,!#Q?,6!#Q%5!#QS0!#Q%K=\g02clS=]Q<>Q46!uz$1!#G$%!-Z%&b!tY%!'h0-1S=^f<Q46O1!vf$=Q=^!v\$!w@$Q<qQ=^!#Oa'!st69!st/S=_O1S=`!z?4!#HR/:!tj%!x:'g02e!'fO$!t/$3{Q=_!sY39O2O2S=!#6u$CQ1=!#L9$Q3{!$W=&!s=$!$TM4!%Mx$9gf1!%Ml+!$T_'!$W,@RQ!-a;+N!&51%:CQ6L!wE$!%7z%!%<{E!th&1!-^S%Q!-_L$bf1!vX/!ug$V!&%\%1!v?$3pB!%<0+!#QQ&,1SO!'b908!wp&=`!vY$aO1O3eQ1xfA!xt$f0O6i2P1A!sU$PQ!{m&s!{m&=\Q!yH&;!yH&<tf<Q!{B$!x}%<t!x}$<u!xr,!{e%<O1O1S=b!x[2!sC%=!$R@$!xP%!yo'bO2!t{'bQ=b!tv,;!tv%!tq%!#6E0fe!#R7$f:f1g02eNf1Q=ZQ1uQ3Tf0O5O2i2Q2Hr!t8$Q!s+$0!sb%i2R3Hms!s{$R!#X7$i2S4__rc!s4$S!sS$Ri2T4Hinv!s4$Tf1f0O2n211100001012!s/$0!#]Z$Ni2U3Hf!t<%U!sSEV2H!0,k$V!sRC!s+$1!sL'0!sL-123000i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc0!s4$\i2]3Hs!v$%]i2^2K!#WK$^i2_3K2!s3%_!t^+0!uX;`3K2!$=q$`!v,Ea3K2!s3%a!u`7!sS1b3K3!t$%b!sSEc3K3!s3%c!sSEd3K29!s3$d!sSEe3K2!&4z$e!sSEf2K!&5\$f!sREg2K!&6>$g!vWEh2K!'{<$h!s~Ei3K1!tS%i!t#Ej3K1!tT%j!sSEk3K1!~1%k!sSEl3K1!y\%l!u&Em3K1!xZ%m!sSEn3K1!s3%n!sS=i2o2P!sy%oi2p3P2!v2%p!{9Eq3P2!v2%q!t[Er3P2!&av$r!sSEs3P2!x6%s!sSEt3P1!sS%t!sSEu3P1!tU%u!sSEv3P2!x6%v!sSEw2HK!s2$w!w3?x6USTRM!#;K$xi2y!s6%!'{@$yi2z5UWIN!s5%zi2{4UPB!s4%{i2|3US!s3%|i2}3US!sm%}i2~5Htt2'!s5$~i303HfPpB0130i313HfS!s3$1!xBD323_H!x|$32!uiD333_H!s3$33!sSE42_H!sR$4!v>>354Hcf!u>$35i364Hmc!s4%6i374Htt!s4%7i384Hsp!s4%8i393BLd!s3$!#?@$N!s2%i3:3BLc!s3$:i3;3TDl!s3$;!sR,3:!s8%i3<3Cpb!tr$<i3=5C594!uU%=!vWE>5C593!{u$3>!v+E?3C!#3V$3?!sSE@3C!tW&@!sS?2124i3A3_H2!sS$Ai3B2M!xv%B!t4EC2M!y=%C!sRCp!y6Hp!y/Hp!y%B!tl'D3Har!sS$D!syG2]!sL'1!vH:!tG%i3E3HD!v{%E!tTEF4HPB'!sT$F!sTEG3HS!sS%G!{Z?H3HL!{/%Hi3I3Hpd!sZ$Ii3J3Hb!zO%J!z@EK3Hbv!sS$K!sS=i3L4HBI!t=%Li3M5Plens!s]$Mi3N4Plen!s4$N!t@EO3Pdl!sS$O!sSEP3Pfc!sS$P!sSEQ5Pb!#EB%3Q!uD?R3HP!uC%Ri3S3Hmx!sZ$Si3T3Hm!u@%Ti3U3Hkm!s3$Ui3V2Hk!s2$Vi3W3Hn!u9%Wi3X2H!tp%Xi3Y2H!sd%Yi3Z2HD!s2$Zi3[3HAG!s3$[i3\3HPu!s3$\!uJE]2HB!sR$!zY,!sR<^2!u2&^i3_2!uK&_i3`1!u0%`i3a2!u/&ai3b1!u-%bi3c2p!s=%!s8$2Mi3d1!xM%di3e1!u{%ei3f2m!{\%fi3g4reg!sK%go").
Qed.

(* [comment removed for export] *)
Definition RNEXT (j nl : Z) : word := if j - 1 =? 0 then TGT nl else ((waddr! (AddrU.f_send_tree + 0x11c)) : word).

(* [comment removed for export] *)
Lemma repi : forall regs m0 m s n c nl j,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m s -> RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 1 <= j < 10 ->
  sb_room PBL s (BL c) ->
  let s' := send_bits s (BC c) (BL c) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x11c)) : word) m s6u_rom) (mkst R (RNEXT j nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m' s'
    /\ ((if j - 1 =? 0 then GREGS R n c nl else RREGS R n c nl (j - 1) s')
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HUB HbC HbL Hmc Hsp.
  intros regs m0 m s n c nl j (HB & HPu & HAG) HRr Hn Hc Hnl Hj Hroom. cbv zeta.
  open_br HB HPu. rregs HRr. kd HK.
  pose proof (HbC c ltac:(lia)) as Vfc. pose proof (HbL c ltac:(lia)) as Vdl.
  assert (Efc : pb (ds_bl_tree_fc ds) c = BC c) by (apply pb_small; lia).
  assert (Edl : pb (ds_bl_tree_dl ds) c = BL c) by (apply pb_small; lia).
  assert (Hchk : zaluw ALU_SRL (pb (ds_bl_tree_fc ds) c) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (apply srl_check0u; lia).
  unfold sb_room, Buf_size in Hroom. unfold RNEXT, TGT.
  destruct (Z.ltb_spec (16 - BL c) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|]; destruct (Z.eqb_spec (j - 1) 0) as [Ej|Ej].
  - (* [comment removed for export] *) destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + subst nl. run 120%nat [false; false; false; false; false; false; false; false; false; false; true; false; false; true]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; 0; 0; 0; 0; SP; j; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; regs_of HR Hfr).
    + run 120%nat [false; false; false; false; false; false; false; false; false; false; true; false; false; false]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 120%nat [false; false; false; false; false; false; false; false; false; false; true; false; true]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold RREGS; split; [kregs HR Hfr|]; repeat split;
            first [ bv_flush (1%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
  - (* [comment removed for export] *) destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + subst nl. run 60%nat [true; false; false; false; true]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 47)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; 0; 0; 0; 0; SP; j; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; regs_of HR Hfr).
    + run 60%nat [true; false; false; false; false]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 47)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 60%nat [true; false; false; true]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 47)]
        RP [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; j; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold RREGS; split; [kregs HR Hfr|]; repeat split;
            first [ bv_keep (1%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
Qed.

(* [comment removed for export] *)
Lemma rep_loop : forall jn (j : Z) regs m0 m s n c nl,
  j = Z.of_nat jn -> (1 <= jn)%nat -> j < 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m s -> RREGS regs n c nl j s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  sbs_ok PBL s (repeat (BC c, BL c) jn) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x11c)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m' (sbs_run s (repeat (BC c, BL c) jn))
    /\ GREGS R n c nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB HbC HbL Hmc Hsp.
  induction jn as [|jn IH]; intros j regs m0 m s n c nl Hj Hjn Hj10 HC HRr Hn Hc Hnl Hok; [lia|].
  cbn [repeat sbs_ok sbs_run] in Hok |- *. destruct Hok as (_ & Hroom & Hok).
  destruct (repi regs m0 m s n c nl j HC HRr Hn Hc Hnl ltac:(lia) Hroom) as (R1 & m1 & Hms1 & HC1 & HR1 & Hfr1).
  unfold RNEXT in Hms1.
  destruct jn as [|jn'].
  - replace (j - 1 =? 0) with true in Hms1, HR1 by (symmetry; apply Z.eqb_eq; lia).
    cbn [repeat sbs_run].
    exists R1, m1. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1 | exact Hfr1].
  - replace (j - 1 =? 0) with false in Hms1, HR1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH (j - 1) R1 m0 m1 _ n c nl ltac:(lia) ltac:(lia) ltac:(lia) HC1 HR1 Hn Hc Hnl Hok)
      as (R2 & m2 & Hms2 & HC2 & HR2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HR2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* [comment removed for export] *)
Lemma rep_arm : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> k + 1 < mn -> mn < 10 -> 0 <= mx <= 138 ->
  sbs_ok PBL s (repeat (BC c, BL c) (Z.to_nat (k + 1))) ->
  let s' := sbs_run s (repeat (BC c, BL c) (Z.to_nat (k + 1))) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_2.FXG.Walk.CI m0 m' s'
    /\ GREGS R n c nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB HbC HbL Hmc Hsp.
  intros regs m0 m s n pl c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hmn Hmx Hok. cbv zeta.
  destruct (rep0 regs m0 m s n pl c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hmn Hmx) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (rep_loop (Z.to_nat (k + 1)) (k + 1) R1 m0 m s n c nl ltac:(lia) ltac:(lia) ltac:(lia) HC HR1 Hn Hc Hnl Hok)
    as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HC2|]. split; [exact HG2|].
  intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Walk.
End FXG.
