                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u TrApi6u CompressBlk6u_1 SendTree6u_1 SendTree6u_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6u_3 () := KReplay.lz_vm "#$JlC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6U<SendTree6u_12CI!ud25Logic3and00C9!t6U2E17BitsLib2BR!tx`6Segs6u8s6u_segs!y^>Z02!v3m4PURE!urZ6MemRel9!s7$_out!wrnGI!ssm5DREGSC56Stdlib6ZArith6BinInt1Z2le!w4@1!s`>t!sB<3add!z,82ex00I8!uSU6CatSim6msteps00C!sjV8PropExec4mkstK!~~D!#4;,!u9-4True01!{Wg7s6u_romC<!x\j33FXG4Walk5MREGS!wJ:q!#5Q=4bool!~p\9SymEx2Tac6reg_in!{/nCLOBIK!u-A2!y-agetrC!#8Ae9SendModel4BINV!#9<s7tree_id!#8pX!t%36ZIface3ar!ush!tx6fc!t#zdl!uwn7arr_len!tzt>ds_pending_buf!yxhTree!yx$9!v#$lens!u-t;ds_bi_valid!t't9!t'%buf!#9=<pow!tFt:!wS,!#A,a3BRH!siZ8DSLayout8dsl_SIZE!soc=p!yy/!#8G8or!#8#[!#@}%;sub_franges!v\b6BR_out!unc;dsl_scalars!src:dsl_array!sqd9dsl!wW$A!w7a6mappedC!#I27notK!#L1B2!wmb8BR_cells!u>a4cell!t{<3nat!#O=-!sE71!tOa5!u;%!#8|qge!{#[7TreeMem9!z-%!#:hi!#8e+4tof!#9`q5tsize!ufjfcK!#AL{3!|=86eq_ind!#9d;>pow_pos_nonnegI!#Is<0!sj<:pow!sf&!#F$<list01I4!sj&9micromega:ZM!s1';!t#%!v5$!#H|>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#P\3!uq31!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#Og:1!#M_A1!t:A=!t:0C!yw<4fin!#:[88!}D%_!#K9t=ds_bl_!#J>&!#E3;mul!#QT_:TreesApi6u:call_frame!t>=sub!#Rll4Htt2!t:<6modulo!t=`7Tr!uR$6ubt_S8!srn1!srh7ubt_pb!ssi8ubt_win1!#IFcp_wind!#K~X!te49ubt_strm!tfd6p!sn$!tdq8!{6m5KREGS!u\Z:!#\d$Expr2zw!#50+5Lists7ListDef6Forall02I!#DwY!t4%8sideco!#jU]!so+c_deno!#DpZ!#_R+3mkEC!#Gc;app!#?rA2!tPd6NoVa!#H,X!x~93stF!v6eF0'K!x[j1K!#u_?5Instr;branch_!sX$4K!{4d4e!#@5$!soj2!sok!v'U!sXU2!~kfed!#F\E8!sJF5!#CjH3!sqF!sJG7!#KC75False00!#57B1!#4F`9scs!#4Gi=!t`%_of_rev!#Ec73and!u$\!t8,7pins_ok!#J~<prod00I!{hj0K!t7A1C!wk:3nth!#JrD7!z-I!zU7!#PS:2!syD5Psatz06!sOK2!tLN!#M;6!#Q;+3!sD@1!|@F6!vrE4!uNK5!sOK7!tCE5!xv,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#K9<;le_preorder!|#<:comparison!{<>!sL/!#7@fvv!~Qd8vb_goals!uQ<3nat!#uyh;LmatchModel8pb_range!#Qp~_fc!w+e3vf!#6Xd8f!w,&!sperg!ww&!#:>_6region!$$2e;symex!#Xx$!#F9oC!#EL`9sym!$8/%1!vJbsentry!#;>[!t_5!#Lca3run!w~e!uK$!t_%!#Lf;6length!$;g=N00C!$1{?;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!}ce7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#H/_!v2+_log!zWA4BvWf!#g+9x!#E|-!#eq1tra!wyc6s!#uv^!yW,:!$8X$_sub".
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
Local Abbreviation DP := SendTree6u_2.DP.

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
Definition MREGS (R : bvmap 5 word) (n c nl cnt : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl /\ getr R 24 = zw cnt.
Local Ltac mregs H := destruct H as (HK & P23 & P14 & P15 & P24).

(* [comment removed for export] *)
Definition XREGS (R : bvmap 5 word) (n c nl cnt : Z) (s : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl
  /\ RBr 26%bv R s /\ getr R 25 = zw (ds_bi_valid s) /\ getr R 24 = zw cnt /\ getr R 8 = zw (ds_bi_valid s).
Local Ltac xregs H := destruct H as (HK & P23 & P14 & P15 & HRB & P25 & P24 & P8).

Definition MP (plp : list (Z * expr)) : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.KP ++ [(23, EVar 39); (14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (24, EVar 46)] ++ plp.
Definition XP : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.KP ++ [(23, EVar 39); (14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (26, EVar 48); (25, EVar 35); (24, EVar 46); (8, EVar 35)].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ec_blk : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 1 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> mn <= k + 1 -> k + 1 <= 138 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) -> pl <> c ->
  sb_room PBL s (BL c) ->
  let s' := send_bits s (BC c) (BL c) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x698)) : word) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m' s'
    /\ (MREGS R n c nl k
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HUB HbC HbL Hmc Hsp.
  intros regs m0 m s n pl c nl k mx mn (HB & HPu & HAG) HD Hn Hc Hnl Hk Hkm Hk1 Hmn Hmx Hpl Hplc Hroom. cbv zeta.
  open_br HB HPu. dregs HD. kd HK.
  pose proof (HbC c ltac:(lia)) as Vfc. pose proof (HbL c ltac:(lia)) as Vdl.
  assert (Efc : pb (ds_bl_tree_fc ds) c = BC c) by (apply pb_small; lia).
  assert (Edl : pb (ds_bl_tree_dl ds) c = BL c) by (apply pb_small; lia).
  assert (Hchk : zaluw ALU_SRL (pb (ds_bl_tree_fc ds) c) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (apply srl_check0u; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - BL c) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|]; destruct Hpl as [Hpl|Hpl]; try subst pl.
  - run 120%nat [true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (EApp1 2 (EVar 39)); RVal (EVar 35); RVal (EApp1 1 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33)]
        (DP [(1, ELit 18446744073709551615)]) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold MREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 120%nat [true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (EApp1 2 (EVar 39)); RVal (EVar 35); RVal (EApp1 1 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33)]
        (DP [(1, EVar 42)]) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; k; pl; mx; mn; SP; 0; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold MREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 80%nat [true; false; true; false; false; false; true; false; false; false]
        [RVal (EApp1 2 (EVar 39)); RVal (EVar 35); RVal (EApp1 1 (EVar 39)); RVal (EVar 47)]
        (DP [(1, ELit 18446744073709551615)]) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold MREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 80%nat [true; false; true; false; false; false; true; false; false; false]
        [RVal (EApp1 2 (EVar 39)); RVal (EVar 35); RVal (EApp1 1 (EVar 39)); RVal (EVar 47)]
        (DP [(1, EVar 42)]) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; k; pl; mx; mn; SP; 0; ds_bi_buf s].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold MREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

(* [comment removed for export] *)
Lemma ep_blk : forall regs m0 m s n c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s -> DREGS regs n c c nl k mx mn -> 0 <= n <= mc -> 1 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> mn <= k + 1 -> k + 1 <= 138 -> 0 <= mn < 10 -> 0 <= mx <= 138 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x698)) : word) m s6u_rom)
    /\ MREGS R n c nl (k + 1)
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6u_3 ()) [] "#0+sp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8!sP%?O1S1@pB1000S1AQ1Ag003ng005OS1BQ!s%1g005mp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsf8f7f6O9g007:S1Cg007US1Dg008WS1Eg009dS1F!u?11!uT71!s/11!uf+GO1S1HO1S1IO1!s$,S1JO1S1K!s:/O1S1LQ!t=61Q!sO5MQ!tf91Q1J!sR1O1S1N!v#<f8f7O;Q!us$:BS1O!v>/7O3g00;QS1Pg00<Y!sa1O3S1Qf9f8O3O2g00=fS1R!sI%2spp,1tp,2mcf;f7f6f6f5f4f3f2O<!t<%?6S1Sg00?RS1Tf8O2S1UQ1Sf8!s\$O2O2Q1CQ1S!u_$3O1f8O2!sF$!s7$1!s%'!w-&VO1S1WO1S1X!sa+Ug00@0S1Y!sZ&2!s%@:!vU3!t#%ZO1S1[!sz%!tn$7g00@LS1\f9!ti'!sD%SQ1\f:!s:,!tB'!w_+!{]$]!t%,^!uY,Tf9O2Q1Y!sz&2Q!|c%_O1S1`!v&/Tf;!u}%;Q1^O2!w?$@iS1aQ1=!s%$Cg00ACS1bQ!{#$BGS1cp,2fxfEg00CIS1dQ1;Q!{<E1!u0-!tV$e!u-'f!vH7O1S1gg00ClS1hO3S1ifCg00DHS1jO5Q!tS'0Q!tN61!s+11!sA1e!t=9!tC'kQ!t>%lfCQ1jO5O3!u{%ETS1mf0fAf@f?Q1\f>!wa,S1nO5Q16Q15O1S1og00FmS1pg00GGS1qg00GgS1rf0g00HoS1s!w/$J?S1tO3S1uQ1p!#4W$J_S1vf2f!s{$wQ1vfGf1O2O3!#4V$i201rpB1120O2O2i211RpB0121O2!sH%!s+Sf0Q1DQ1EQ1LQ1MQ!~9?:f9!~9$Q!~41:O3Q1PQ1Qf<f;O3!yr&!sI0;!sI+=f<O3Q!~68?f;f:f:f9!#6F%<!zb,<O2S1xQ1Sf<!~+;<!{,%<Q!}g-xQ1Yf<Q!|}'x!{N&\f=!|x4nQ!|M1=!|M%=Q!|=3?O2S1yQ1Sf?!|@&Q!|;-Q!|6$!z\+IQ1ifGQ!zp3l!s:&!yq$Q!yl$EfDfCQ1\fB!ti-5Q1oQ!y3'Q!x}%K!x}/!xx,!xse!ww0=!ww+@f?!ww;Bf>f=f=f<!x#$9!ww&!v:%!wm;?!wm%?!wm/yQ1Yf?!wm+!sg$>Q1\f@!#5g5A!#5g-!wy0@!wy%@!wy4B!tB%B!wv&f:!uc2H!~A'KaS1z!{S&I!sh$g00M4S1{Q!~&$NOS1|g00O^S1}fJf0O2Q1}!sk%0O2S1~O3i222t'!w_$!tQ%{!x,$|g00Q7S20!s]&20!s],21!x>$!sW'p!#?T$RPS22!s1%ScS23fIO1O2!#;q&g00UCS24!s<%!zEBNQ1ifL!zE6L!zE3JfIfHQ1\fG!zEBP!zEAf0Q!vh+KO!v#0Q1}fM!vY%~!un0!sF'20!sF&!v66Q!v1$Q23fL!v+/Q24!s7%!xg+!t;-N!t;BN!t;EM!t;3M!zR'!w:<RQ1ifP!w:6P!w:3NfMfLQ1\fK!w:BT!w:E!um-P!umBQ!umEP!um3P!um'!sq1R!sqEQ!sq3!s7$!v^>VQ1ifT!v^6T!v^3RfQfPQ1\fO!v^BX!v^M20fT!uKET!uK3!s7$!sO6U!sO3UO1!ur>ZQ1ifX!ur6X!ur3VfUfTQ1\fS!urB\!urE!u%1W!u%3XO1f=!~4,Y!u_&!#6c%g00V[S25fZ!uy%SQ!s2%!te$9O1S26!yP+!sY,X8S27!sY'YQ!s2%g00YSS2!#H2'!#H`$29Q26O2S2:!#8'/g00Z0S2;!tF-!s2$!u0&!#5pB_Q1if]!w06]!w03[fZfYQ1\fX!w0Ba!w0E!u2&Q25f\!vM-\O1Q!vE5Q27f]!v@-]O1Q!u{2Q2;!sI'S!s2&!uv1!st1^!st-^!st9^!st-^!st/!vj>cQ1ifa!vj6a!vj3_f^f]Q1\f\!vjBe!vjN7f`!uN-`!uN9a!uN-a!uN/p,3HLbg00[L!#G#$!#QP/4!va/p,1SO2S2<!s5$\p,1Sg00\OS2=O2S2>Q28Q2!#N6$!#KC$WO1S2?O1S2@O1S2AO2S2BO2O2S2C!t#/g00]XS2Dp,1pO1O2S2E!t1%Q!s:'!t~'S2FQ2BO2S2GO2S2H!#@8$^fS2I!uS$>!sX+!ud&!uG$!tA%J!sS%_@S2Kp,1F!u9&!||'2!#N\$2LO1!tR%!#Up$8O1S2N!x2%!s^;2!#N/3!s2%4O1S2OO1S2PO1S2Q!#N&'2R!s1,!vq$TQ29!t2A1Q!s[,O2S2U!sB$7O1S2VO3!s]'!vN23!{n%S2WO2S2XO2S2Y!{/>hQ1iff!{/6f!{/3dfcfbQ1\fa!{/Bj!{/D2CQ2Y!up$HQ2X!tl>lQ1ifj!tl6j!tl3hfgffQ1\fe!tlBn!tlE!tc%CQ2JQ2W!tl>pQ1ifn!tl6n!tl3lfkfjQ1\fi!tlBr!tlEJQ2Wg00`J!#R#Hpfofe!#[~&aPS2Z!s^/fp!sU'foO8!sK%b\S2[Q1E!sB%fo!~p%24foO1!sH%cgS2\!sH'p!sH'1P!tT-fp!#K/&e1S2]!sr%Q2=!{X&]fp!zw4!#Uk$f6S2^!v2$@!sq'0O1g00fOS2_Q1?O1S2`O3O1S2aQ!sQ'!vW$1Q!s?%!v\%i231x!va$!{y&!s$'!tO$!u|1q!u|+p!u|$Q!uw%!s=$fp!uw+p!uw$Q!ur%q!sV&!ur6q!u\+q!um3q!um7Q!u@/s!u@4!u;5!zS>uQ1ifs!zS6s!zS3qfpfoQ1\fn!zSBw!zSE!vm1s!vm+r!vm/t!vm$s!vm+s!vm/t!sV$s!vm7t!v\+t!vm3t!vmDv!vmH!tq'u!tq$t!tq+t!tq/u!tq$t!tq7u!t`+u!tq3u!tqDw!tqD!x^>yQ1ifw!x^6w!x^3uftfsQ1\fr!x^B{!x^E!vK$w!vK$v!vK+w!vK/x!vK$w!vK7x!v:+x!vK3x!vKDz!vKF!t\$x!t\/y!t\$x!t\7y!tK+y!t\3y!t\D{!t\B!x#>}Q1if{!x#6{!x#3yfxfwQ1\fv!x#Ap+01@!x&E4fz!v9/|!v9${!v97|!v$+|!v93|!v9D~!v9D!tP'}!tP$|!tP7}!t?+}!tP3}!tPC!v,'!tS=!wd=p+01BQ1i!sj$!wj5!s=,!wm-}f|f{Q1\fz!wmED!wmE\Q1E!t6$!v<$~!v<6p+01A!v-'!s3$!vB2!s:$!vEGC!vEB!tG6B!t3/B!tG6B!tGGD!tG>!wdAF!wd&D!wd9D!wd2!tt%!vB$!x&%\f~!wmEH!#NRD!v63D!uz/E!v66E!v6GG!v6@!sq'F!t,6F!t,GH!t,<!w;AJ!w;&H!w;9H!w;6F!u~%!wY%\p+01C!w>EL!|,E!uc$H!uw6I!uwGK!uw>!so'J!soGL!so:!vfAN!vf&L!vf9L!vf6J!uR$!w+&!vf$G!vfEP!vfJL!uaGO!ua:g00g1!#KSG!uq$p+01Mp+01C!#K\&h9S2b!#5D%NQ2Mg00i<S2cQ!s%7g00i[S2d!#SP$eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kQ2;!t=$O1O5!xG$!t5,!#St%!#_N$lQ2k!uy+!sQ42TQ2eQ27!sq;2UQ2gQ25!sF+g00j:S2m!sH,!t%&!wx'!uA$d!w4'g00k>S2n!#bl$!sl'2O7!#;q/!t>'OQ2MQ!uQ+N!t^4OQ!uE@O!uE0!se8!uE-!sF%!u@+O!u@BQ!u;/N!u;/!{vAS!{v&Q!{v9Q!{v6Op!yc+!{v&L!{vEU!{vE!u~'Q!w,0P!vF4R!w,AR!w,0Q!sF7!w,-Q!w,1R!w,OQ!w,1!t2-S!tqAS!tq0R!sF7!tq-R!tq1S!tqOR!tq,!xvAW!xv&U!xv9U!xv6S!t/$!v#$!xv&P!xvEY!xvMU!vcAV!vc0U!sF7!vc-U!vc1V!vcOU!vc/!t0-W!tP0V!tP4W!tP0V!tP1W!tPOV!tP'!x3A[!x3&Y!x39Y!x36W!t,$!u\$!x3&T!x3E]!x3MY!vB0X!vB4Z!vB0Y!vB1Z!vBOY!vB,!t--[!t-0Z!t-1[!t-OZ!t-%!wHA_!wH&]!wH9]!wH6[!t'$!vJ%!wH%X!wHEa!wHM]!ux0\!ux1^!uxO]!ux%g00lQS2o!si&_p,!~i%^p,1tfVO6!t,,_Q1\!#n{+mZS2pp,1tO1O2S2qQ29O2S2rQ2VQ2eg00nmS2s!sG%!tG'0!t$+O2!tK%10A!t+&`!tH'_g011JS2tfW!tL/`!#?Q'pQ2!tC&u!t;%Q2s!s9$!t5&1}!t|%2!t4&Q!uT+a!t2'`Q2tfX!t,/aQ1\Q2u!u<$!s|8!u3%`!s|+g012eS2v!#~9$!t+'tO2!s7$!s}'cQ!v0'Q!v'1!$1<$wO7i241a!xY$4f!$1Z'!sp%S2xf|!w%&!ty-b!sz;Q2x!uf%!tc$!u}%b!u#$!tb0d!#p1611Q!$AK$S2y!#pn&zO2S2{!t9&1!$F0-7O1S2|O1S2}!sQ%~Q2wO7!u=+!$4P%!tJ$S3!#PD$!w|%6!v:0!t''2~!u8&30!u8-!vu%c!u85e!ws${!z1%31!sk-!tS/!vj&!tS&2f~!tP4dQ!sc0!tP%!xL'3AQ29Q2AO2Q1YQ1T!y1%!#xe%!s<-BO!$;H/!sH'!ti$3g013iS34g014E!sv%f1O3pB0000i252H!xj%5Q33Q34!sc'!sz/125Q1hi268__sat113pB2126i27!s8'4!s8$7S35!sj$Bg014iS36g015IS37O1g0165S38Q!s3'US39Q1Bf1O2S3:g0173S3;Q1B!sE$7QS3<g0185S3=!s;'8`S3>g019?S3?Q3?g019_S3@g01:?S3A!tG%:jS3!$Qs$1;MS3C!}H$3O2S3Dg01<0S3E!s9$!$Jw&!z,+3FO2O3g01<SS3GQ!sk$!s+'DQ!s\%!zQ$3HO3!s6'!w+$IO3O4g01=:S3J!x&$=ZQ!u-&Q3@O2S3Kg01><f0f2g01>nS3LQ1qg01?HS3MO2S3NQ1p!s9&hf0f2O2Q3MO3dg01@T!u#$Tf1O3O4S3Oi284__ff!w<$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xW$;!sr$p!s+$\f0Q3FO2!#6V$f0!uU$!uJ$O3!xg$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~<$3FO2S3PQ31!vt$A3S3Q!vk$1!vX$!{j'gf0!{i2g01AQS3R!|L$O!y7$SO7i2>1z!u9$>f1Q3Pf0!|X/fQ3P!sm,3SO7p,3HspQ1!$Bi'!#~/-VO1S3TO1S3U!xl'Vp,2spO2S3WQ!$C}%!$$>$3XO2S3Yp,3Htt!sv41Q!$W<+S3ZQ!#:2+!sQ'\!s:+g01C0S3[!tw$!#68%O2O2S3\!tp1!$PF-2Q2OO1S3!$RS'!s$+2!t[-3O1!sy-Q1S!#7A+!#67%2!#6=,!sr0S3^O2S3_!tX%`!$,-$mc!t''T!$FU%S3aQ!#?;$,2mc!#?;+!tE-S3bO2p,6Hfr112g01CM!#VB$3mem!#<&$!#WE/!w'%3VO7Q1CQ3!$#1$Kp,1Fg01D`S3c!sH+2S3dQ3VO3S3e!sM$]!s|%Q!s=+f!s=$!$+z&3d!u|$!$I4&!$+v$3g!sG'F!sG0!#J3+!sL$hO2S3iO2S3jO2S3k!#C'@o!#C'%m!#C'8m!#C'5kp+01jp+01i!#C'%h!#C'C21!#C'C3YQ3k!vh$eQ3j!u+@23!u+%21!u+8!s=&!u+1op+01n!uJ&!u+$l!u+E5!u+E!t{%CQ3fQ3i!u+A7!u+&5!u+95!u+523p+022!uJ&\p+020!u+E9!u+E!t{%CQ3gQ3h!u+A;!u+&9!u+99!u+67p+026!uJ&!u+$4!u+E=!u+EgQ3hg01E=!#`j/!}U'p!$fZ0p,2ra!$R^0p,2HH!$WL'3\!#;W%l!v$$_!#8N$g01FLS3m!#5M'!#@G%TO3S3nO2S3oO2g01Fl!tB-HUBO3!#96%3!#32%N!s\&g01H8!sR5Y!$:6'g01ID!sG9!~9-g01JQ!sL9g01K_!sN-Lh!sN<N7S3p!sQ-O>!u<<Q!sO'!uA,Q1Cg01PMS3!$-%%!v{0+02D!#R0$!xH&!xE$DQ1dQ15Q1FQ2PO1S3r!$`<$3s!tO$Q]S3tp+02?O1!y[&!sc9!#;6$u!sc&vO2Q3t!ys&!$Vs-1S3w!sn>X!sf&x!sf$p+02>!tFB!#9s%GO1S3yO1S3zO1S3{!sn&|!tV/!$]:-!s{B2Q3y!#:\$}!sp&~!t`+=!scCIO1S40!s^%41!s^+<!u@FH!tC$42!sc&3!sc+;!sc%!s`:3O1!sX&4!sX+!ww$O2!s$/!#3O@!#v&%2!#v&82!#v&52Bp+02Ap!xR%!w&$?!#3OD!#v,Ap+021Q!{$;F!{$5GQ3s!ul+B!w'7GQ!zO1!#sb,S45!sX:!zA,A!sH:!ys$w!sA8!yD,@!sc9!y--?!sH:3!{j3!sE14!uj1!xX3!su1H!vB/C!t?7H!vB2D!}k046!sX8x!w>AHQ!}71A!}7AH!vV/!w;8H!vV/@!sH:3!vx3!sE14!u~1!|-M!#zu%2!#zu82!#zu52Fp+02Ep!vm$45!{w;!#zfD!u9/J!x9/E!uz7K!x92!#xQ,S47!sX:x!szD|O2Q!xv7K!w}/D!sc9!w}-C!sH:3!yb3!sE1!w},F!w}5!ss1L!uv2H!{118!tM5L!uv/F!to7L!{12E!{1AL!v2/!vo8L!v2/D!sH:3!vT3!sE1!v2,G!v21!{/A!$#>%2!$#>82!$#>52Jp+02Ip!|P%7!{/;P!{/PN!wm2J!vqAO!wj/I!sH:!zb$8!sA8!wV,H!sc9!wV-G!sH:3!y;3!sE1!wV,J!wV3!sq1P!uB/J!t;7P!z-2I!v;AP!uV/!v;8P!uV/H!sH:3!ux3!sE1!uV,K!uV/!z+AR!z+&P!z+9P!z+6Np+02Mp!zJ%!uu$K!#?=DT!z;PR!wH/L!v,7S!wH2L!wHAS!wH/!sw:!wH-K!sH:3!y,3!sE1!wH,N!wH1!so1T!u22M!u2AT!u2/M!sH9!u2-L!sH:3!uT3!sE1!u2,O!u2,!yRAV!yR&T!yR9T!yR6Rp+02Qp!yp%!us$!$o',S49!yU;X!yUPV!w#+49!v+7W!vp/P!sH9!vp-O!sH:3!x]1!sE3!vp,R!vp/!sm1X!tY/Q!t77X!tY/P!sH:3!t{3!sE1!tY,S!tY'!xIAZ!xI&X!xI9X!xI6Vp+02Up!xg%!xI$S!~uE\!xFPZ!vK/S!v%7[!vK/!sH;3!w_1!sE3!vK,V!vK,!sk1\!t5/T!t57\!t5/S!t54\!t5/W!t5%!wXA^!wX&\!wX9\!wX6Zp+02Yp!wv%!wX$W!wXE`!wXP^!v#/V!v#7_!v#/V!v#4_!v#/Z!v#'!si1`!si/W!si4`!si/[!sE%!vh?b!vh&`!vh9`!vh6^p+02]p!w-%!vh$[!vhEd!vhPb!u[/Y!u[4c!u[/^!w/7d!#Vp&`!#Vk%:!sV%,1S!sU@F!#mz$4;!s]&<!s]$Q2qO1S4=!s_@3yO1S4>!s_&?!t>&2mc!t?B1HO1S4@!s^&A!t?%!#~V,1!s%02@!#nn,4BO1S4C!#JJ$D!t4=26!t+&E!uE&TO1S4F!teA]O1S4G!s_&H!te&!t^44B!t^/IO1S4JO1S4K!t'A4O1S4L!t'&M!t'&T!vHCGO1S4N!s\&O!uB&{O1S4P!s_AVO1S4Q!s_&R!uB,2Q!$%m%4SO1S4T!xOAUO1S4U!sl&V!tM&6O1S4W!tMA1Q3T!t5%!#ak%4Y!tR+2?O1S4ZO1S4[!slA2Q1W!sl%\!sl&]!tR&!uU$^!sd=4Z!sW&_!tE,|O1S4`O1S4a!{vALO1S4b!sg&c!sg&!s_$d!t~AeO1S4e!s_&f!yW;1!#w81!s%~!s%94!%Rj/!s$yS4gO1S4h!yvA!}$$i!vO&j!vO&XO1S4kO3!~799!sT&l!sT%3dO1S4m!#_I2!s$3!#8a@f!#8a%d!#8a8d!#8a5bp+02ap!#9#$\p+02_Q!#8aCh!#8aAM!ui0fQ!#7jAgQ4<O2Q!#7L6gQ!#76BgQ4AO2Q!#6C6gQ4EO2Q!#6,6gQ4HO2Q!#5C6gQ!#5,@gQ4OO2Q!#4g6gQ4RO2Q!#4<6gQ4VO2Q!#3v6gQ4YO2Q!#3K6gQ4]O2Q!#3$6gQ!~r$!~b7gQ!~L$!~D7gQ!~-$!{67gQ!zx$!zp4gQ!zb$!zZG!sw1h!xE=h!xEDh!xE=h!xE=h!xE=h!xEBh!xE=h!xE=h!xE=h!xE=h!xE=h!xE=h!xE=h!xE=h!xE:h!xEI!#3w@j!#3w%h!#3w8h!#3w5fp+02ep!#4=$\p+02c!#3wDl!#EZOj!z7=k!z7Dk!z7=k!z7=k!z7=k!z7Bk!z7=k!z7=k!z7=k!z7=k!z7=k!z7=k!z7=k!z7=k!z7:k!z7K!su1l!x$Dl!x$=l!x$=l!x$=l!x$Bl!x$=l!x$=l!x$=l!x$=l!x$=l!x$=l!x$=l!x$=l!x$:l!x$G!#37@n!#37%l!#378l!#375jp+02!#3l&\p+02g!#37C30!#37On!yrDo!yr=o!yr=o!yr=o!yrBo!yr=o!yr=o!yr=o!yr=o!yr=o!yr=o!yr=o!yr=o!yr:o!yrI!ss030!w\<30!w\<30!w\<30!w\A30!w\<30!w\<30!w\<30!w\<30!w\<30!w\<30!w\<30!w\<30!w\930!w\E!~N@32!~N%30!~N8!s=&!t^&!~N&np+02mp!~l%!~N$k!~NE4!~NO32!yN=3!yN=3!yN=3!yNB3!yN=3!yN=3!yN=3!yN=3!yN=3!yN=3!yN=3!yN=3!yN:3!yNG!sq14!w?=4!w?=4!w?B4!w?=4!w?=4!w?=4!w?=4!w?=4!w?=4!w?=4!w?=4!w?:4!w?C!}eA6!}e&4!}e94!}e532p+031p!~'%!}e$o!}eE8!}eP6!y1=7!y1=7!y1B7!y1=7!y1=7!y1=7!y1=7!y1=7!y1=7!y1=7!y1=7!y1:7!y1E!so18!vz=8!vzB8!vz=8!vz=8!vz=8!vz=8!vz=8!vz=8!vz=8!vz=8!vz:8!vzA!}'A:!}'&8!}'98!}'66p+035p!}I%\p+033!}'E<!}'P:!xl=;!xlB;!xl=;!xl=;!xl=;!xl=;!xl=;!xl=;!xl=;!xl=;!xl:;!xlC!sm1<!v]B<!v]=<!v]=<!v]=<!v]=<!v]=<!v]=<!v]=<!v]=<!v]:<!v]?!|IA>!|I&<!|I9<!|I6:p+039p!|g%!|I$7!|IE@!|IP>!xOB?!xO=?!xO=?!xO=?!xO=?!xO=?!xO=?!xO=?!xO=?!xO:?!xOA!sk1@!v;=@!v;=@!v;=@!v;=@!v;=@!v;=@!v;=@!v;=@!v;:@!v;=!{bA!%TB%3!%TB83@!{b6>p+03=p!|$%!{b$;!{bED!{bPB!x,=C!x,=C!x,=C!x,=C!x,=C!x,=C!x,=C!x,=C!x,:C!x,?!si1D!uv=D!uv=D!uv=D!uv=D!uv=D!uv=D!uv=D!uv:D!uv;!z{A!$`U%3!$`U83!$`U53Bp+03Ap!{A%!z{$!$`UD3H!z{PF!wh=G!wh=G!wh=G!wh=G!wh=G!wh=G!wh=G!wh:G!wh=!sg1H!uY=H!uY=H!uY=H!uY=H!uY=H!uY=H!uY:H!uY9!zAA!$^h%3!$^h83!$^h53Fp+03Ep!z_%!zA$!%Z_D3!$^wO3J!wK=K!wK=K!wK=K!wK=K!wK=K!wK=K!wK:K!wK;!se1L!u<=L!u<=L!u<=L!u<=L!u<=L!u<:L!u<7!y_A!$]@%3!$]@83!$]@53Jp+03Ip!y}%!y_$!%]XD3!$]OO3N!w-=O!w-=O!w-=O!w-=O!w-=O!w-:O!w-9!sc1P!tw=P!tw=P!tw=P!tw=P!tw:P!tw5!x}A!$\9%3!$\983!$\953Np+03Mp!yC%!x}$!$\9D3!$\9O3R!vi=S!vi=S!vi=S!vi=S!vi:S!vi7!sa1T!tZ=T!tZ=T!tZ=T!tZ:T!tZ3!xCA!$[&%3!$[&83!$[&53Rp+03Qp!xa%!xC$O!xCE!$[#O3V!vL=W!vL=W!vL=W!vL:W!vL5!s_1X!t==X!t==X!t=:X!t=1!waA!$ZB%3!$ZB83!$ZB53Vp+03Up!x#%!wa$!$ZBD3!$ZBO3Z!v/=[!v/=[!v/:[!v/3!s]1\!sx=\!sx:\!sx/!w#A!$Yi%3!$Yi83!$Yi53Zp+03Yp!wE%!w#$!$YiD3!$YiO3^!uj=_!uj:_!uj1!s[1`!s[:`!s[,!vEA!$YF%3!$YF83!$YF53^p+03]!vc&!vE$!$YFD3!$YFO3b!uM:c!uM,g01RbS4ng01SCS4og01TLS4p!%J5$3bg01USS4q!tK$g01VXS4r!%:C$W5S4sQ!&%&%!s0$!%]U+!s5&;p+03a!s6,5!s62q!s/%!%G8$!s1%!w<%!s1'_!s1,^!s1,]!sf&1T!s:,\!s1,[!sE&3d!sN2Q1TQ36Q1!%,e$3O3S4t!s/%!s$7g01WUS4u!s0$X]S4v!%Zy-4wg01YkS4xO4S4yO3S4zg01[0S4{Q3Mg01\9g01\kS4|g01^4S4}Q!%wr9!s%pkO1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5Pg01_=S5Q!{^+1S5RO2S5SQ!vK/!sT%TO1S5UO1S5VO1S5WO4S5XQ4sQ4oQ4{Q1tg01`FS5YQ4}Q!t9%ZQ5Q!#e]$4S5[!sR2a8Q5ZQ5ZO4S5\!sB,3MQ5Y!s^'!sf/]Q36Q4oO1O3S5^O3S5_O3S5`p!#C@$Sg01ajS5aQ4yQ5WO2Q!s1&SO2O2eQ!|a,!s<$XO4eQ4n!tC$zQ5[Q5_Q35Q34p-0!zz$6Q37O1Q!%[8%Q3:Q!%Z|+boS5b!%Xo+>Q3?!s%$@g01cSS5c!sB7Q3<!s=9A!t>$!%Zs'3O1O2S5dg01d7S5eQ3DO4Q!%Z6%d^S5f!sm7f3O6S5gO7S5hQ2_Q3?!tx$eB!tYVDQ3G!t_'TO2S5i!tO&O6O8Q3KQ3O!%ZX$!%ZL$!%ZC$pB012;i2?4__p!%ZI$?!vj&1!%U<-f0O!&{p$5jQ1pQ1Bf1Q!%GK%ef!#6V'!#6\&;!s+$?f0Q1Sp+03aQ1XO2!s0$p+03QO!%`Z$<!%Z^%!&+U%B!xj'ZO2S5k!s4'!yb&2S5lO3O1!y&4[!y&1\Q5^Q3L!#5`&O2!t&'kQ5kO3!se4\!se1!zn+!sj%!vi$!sh'lQ5l!sh6]O4eg01fC!sj%O2O6!s$%g01fdS5m!sT/!|@%5XQ5`O3O4S5neQ5ng01gl!se$!t%'cQ!#94$eQ4rQ1BQ!#9&Gb!#9&1b!#9&Ba!s1,!#95?!#9&/]!s1,\Q!#8Y>Q4uO3Q4wQ4xO4S5oO3!uu']!s/'!#3I&!#3n'5X!#37+!s$%S5pf0O4Q!vf+cQ5oQ5pO4S5qeQ5qg01i;S5r!#=C/!$^@$S5s!$^C<3fQ4<O2S5tQ4=O3S5u!sG6?O2S5v!$E~-S5w!sN6AO2S5xQ4DO3S5y!sG6EO2S5zQ4FO3S5{!sG6HO2S5|Q4KO3S5}!sG6MO2S5~!#uz+S60!sL6OO2S61Q4PO3S62!sG6RO2S63Q4TO3S64!sG6VO2S65Q4WO3S66!sG6YO2S67Q4[O3S68!sG6]O2S69Q4^O3S6:!sG6_O2S6;Q4aO3S6<!sG6cO2S6=Q4dO3S6>!sG6fO2S6?Q4hO3S6@!sG6jO2S6AQ4kO3S6B!sG6lO2S6CQ4mO3S6D!sG53sO2S6E!$v7$3a!w8%F!sN6vO2S6G!w^$\p!#FT$!#Eg'!s[$H!s[6xO2S6I!t'&`!sN%J!sN6|O2S6K!t',_!t'3L!s[6~O2S6M!t'&_!sN%N!uy61O2S6O!sN&^!sN%P!sN63O2S6Q!sN&]!sN%R!sN64O2S6S!vP1TQ3!s=$UO2S6!yq$WO2S6XO2S6!y_$ZO2S6[O2S6\O2S6!yR$^O2S6!y;$`O2S6aO2S6bO2S6!y-$dO2S6eO2S6!xt$gO2S6hO2S6iO2S6!xg$kO2foQ5rQ5uQ6kfk!s1$wQ6jfg!s1$yQ6ifc!s1${Q6hf_!s1$}Q6gf[Q5rQ60Q6ffW!s1$2Q6efS!s1$4Q6dfO!s1$6Q6cfK!s1$8Q6bfG!s1$:Q6afC!s1$<Q6`f?!s1$>Q6_f;!s1$@Q6^f7!s1$BQ6]f3!s1$DQ6\f2!s1$FQ6[p+01L!s4$HQ6Zp+01H!s4$JQ6Yp+01D!s4$LQ6Xp+01@!s4$NQ6Wf{!s1$PQ6Vfw!s1$RQ6Ufs!s1$TQ34frQ1hO4!s$S!xY,5sQ3tQ5a!#:<%f!#:<Nc!#:<1c!#:<BbQ!#:GH!#:</!#L_0!#:<K6lQ4}Q5FO1S6m!%;T25t!ul&!sL&JO1S6n!sL4v!sL1KO1S6o!sL4x!sL-|Q6mQ5QQ4CO!}B$p!sT4z!sT62S!sT%q!sT4|!sT,5QQ4!tv$r!sL4~!sL0!#B<$!sI161!tE7z!tE%s!sT43!tE1SO1S6t!sL45!sL026O1S6u!sL47!sr1ZO1S6v!sL49!sr1VO1S6w!sL4;!sr1`O1S6x!sL4=!v,1!sL$y!sL4?!sr1gO1S6z!sL4A!sr1XO1S6{!sL4C!y?02cQ5!u7$|O1S6}!sT4E!sz-ZO2O1S6~!sG0G!ws04}Q5LO1Q5RO2S70!su4I!tK05NO1S7!xo5K!tC-S!sD4M!sD-P!sD4O!t01UO1S72!sL4Q!sj-W!sD4SQ!u[$34!#im&!s$MS73eQ73eg01iVQ6l!#4W%sg01j_S7!&+X%k?S75O2S76g01lHS77Q1BQ75Q1`Q6mO4Q4sQ76Q!s=+4;Q6n!s=6>Q6o!s=6@Q6p!s=526Q6q!sT6GQ6r!s=6L!#SP+!sB4NQ6s!s=6QQ6t!s=6UQ6u!s=6XQ6v!s=6\Q6w!s=6ZQ6x!s=6bQ6y!s=6eQ6z!s=6iQ6{!v769Q6}!s=53rQ5Z!s=6uQ70!s=51XQ7!vI63{Q5S!s=6}Q5P!to60Q72!s=62Q5W!tA6!#Bk$!tt%36Q76O1!#9i<!s$;S78O3S79eQ79Q5rQ1CQ2<Q1Yp,!&+s5!s%~!s%IZO1!s$~1S7:O1S7;O2S7<!#hC%CQ2EQ1Y!#?>+!sE%=O2S7!#J<$!'3@+p+03dO1O2S7?!sZ$!s8'!s[&@O2S7A!s[15!s[-B!s[$!s8'Q4GO2S7CO2S7D!s[1qO2S7!te%q!t&&FO2S7G!sM&3a!x1$!&-5&!v^+!%5b$2Q2|!uo3HO2S7IO2S7J!t9/!#Ac$2S7KQ1Y!s3$Q!sQ%LO2S7M!sQ3bO2S7N!sQ&b!&\R$7OO2S7P!sQ3aO2S7Q!sQ&aQ1[O2S7RO2S7S!sQ3`O2S7T!sQ&`!uH03z!u9,UO2S7VO2S7W!vL01TO2S7X!%{e%!t7%YO2S7Z!t73_O2S7[!t7&_Q!sx%\O2S7]!sQ3^O2S7^!sQ&^Q1!tr$!sf$`!tK03dO2S7aQ1YQ3d!wq&!vD$!&35$CQ!tg+!t<%!sU$e!s?$!tm0g01lhS7fQ1BQ2dQ4uQ1TO4S7gO2S7hQ1YQ7!$v#$2Q7:!v-%iO2S7jO2S7k!ta0!sk&!&K-$!sp,lO2S7m!sp$lQ!sc%nO2S7o!sc7e!s^,pO2S7q!s^$p!s^&rO2S7s!s^7f!s^,tO2S7u!s^$t!s^&vO2S7w!s^7g!s^,xO2S7y!s^$x!s^&zO2S7{!s^7h!s^,|O2S7}!s^$|!s^&~O2S80!s^7i!s^+81O2S82Q1YQ81!s^%83O2S84!s^7j!s^,5O2S86!s^$5!s^&7O2S88!s^7k!s^,9O2S8:!s^$9!s^&;O2S8<!s^64~!s^,=O2S8>!s^$=!s^&?O2S8@!s^650!s^,AO2S8B!s^$A!s^&CO2S8D!s^7!yF,8EO2S8F!s^$E!s^&GO2S8H!s^72!s^,IO2S8J!s^$I!s^&KO2S8L!s^73!s^,MO2S8N!s^$M!s^&OO2S8P!#U<$8QO2S8RO2S8SO2S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2S8\O2S8]O2S8^O2S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8!tX$jO2S8kO2S8lO2Q5rQ2<Q7<!#m7IQ!#m28Q!#m,V5iQ!#lp-S8mQ5gO7!#lP&Q8m!#kXB!#kP$S8n!#kS0T!#kN&!s4&!{}$o!#k@4S8pf!&Mi$!'D$;!&Jd$QO!#<l28qO2!&M`$!&UK$30!#kt1!vmx5g!#oDA!&L?08qO2S8rO3S8sQ5eg01mD!sG$IQ10!%Te$3S8t!wF+u!wC-!#pTAg01mgS8v!t8&7!~U$w!sp+x!x$I!w}+f1!wM%f0Q!vx+O2Q1Yf!#?v$!#pD72<!wC:O4Q5rQ7>Q8l!{F$EQ7!wW&Q8nQ!xc$2G!&F,++02l!x+:!s%%!tr$!s%'4sQ37g01nNS8yg01o:S8z!#MC$ocS8{Q1BQ2!}-$|Q!s?$Q!s:&!#:c$O2S8}!s9'!}_$~O3S90O3S91g020LS92O2S93!t8%Q93!yV'O3O3!yZ'g0218S94Q1BQ!s+%!&Sx$2O2f4g021VS95!x,$O4f1Q!sO/!sU/4O2S96f4Q!sS,3!s2-!s>-O4!zrBg0224S97!#w:U!zt%!&T{$]O2S98Q!zt$99!zt$22XS9:!sJ-!u+$;!z9&3VO2S9<O3S9=!z>&!t=A9;Q5eQ98!zk'9>!{]-!}FR!#zM86O6!tQG!}0,9?!tQs7O6S9@!#34J!vu%7O2S9AO3!tj0!tgs8O6S9B!v=B9!tQR!#9]B8vQ9A!w3+C!#9X+xO8!s$'!#~:B@4__x!$4{$@i2A4__x3!s4$Ai2B4__x4!s4$B!#50$i2C4__p!sV%Ci2D4__p!sV%D!#3^8!&Qs$1\f3!#5Y$3cf2!{C$O2Q1Sf2f!$<O&f5Q1Sf3!#5z'Cf7!s`&!sJ$!s>-9!s>&6!#8X$9D!#6V+Q1Tf5!#6`$5!#6`0!s+;!#6x&@!s+$A!s+$B!#72$!s+$C!s+$Df0Q2<Q2EQ3W!&?%,!&m7$!#6o+1^p+020p+02!%6,$p,4HPBLO<!#7n5AQ8k!s/$?Q7@!#7n11S!#Qp%f!'/='2!s8-+034!#8%?!wL3!#8/&Q8y!#7d0kO2S9E!s:1gO2S9FQ9!#7@$92O2!sc94~O2S9G!s:&9F!sl1eO2S9HQ!#8Q$I!sq+S9J!#8P&J!s}3!tW3jO2S9K!s:1iO2S9L!tk&!tm:!sn+!sc3hO2S9M!u#,!tk%N!sq5!tj6G!sz39LQ!uN%!tT;!sO/N!sM,!#;=,!s$/!#A}'!#:s4!s+&6f5!#:c,2!s2-!s>/!#;\<5O2S9O!sS03!sk9S9P!#;_C!#4LG!#:+&!#5@e!#7t%9O2S9Q!s}J!#=M\98Q9AO3S9RQ5eQ!#<q+9>O7S9S!tG~Q!#>c%T!tG1!#>:F!v5'O7S9U!#:~Y9@Q!#=MF!uWW!uI&!#@0+V!sVBR!uL4W!uL[B!t9G!#>\{9O6S9X!v<G!tQ|:O6S9Y!#LnB!w7$A!tQ5!#?8-!#?@H!#?8$!#?0$!#?$$i2E4__x5!s4$E!#M@%B012C!#>~$i2F4__p!#?V$F!#:i>!#=~$4O2S9ZQ9Z!#?J+6f3!#?I$4!#Gf%[!#?L$4f6O2O2S9\!sR&9DQ3cf5!sL&]!sL%5f6O2S9^O2S9_!#?O&f6!#?D&!t4+8Q8qO2f!&zx&\f9f6O2f8!t1%`Q1Cf!'sz%f:f7O2S9a!#@L,>!sA'!#Oy0Cf@Q1Sf8f9!#P1&9!#@OH!#@gTE!#@m4!s+$Ff!&|w'!#?P&O2!#A,'!&on,!#A61!#?},1Yp!'1B&]!#AF0h!#AK,+034OB!#AI5DQ8j!s/$BQ7C!#AI55!t8&Q26O2!s5,p+039!#WO~!#WOK!|O$!&|U%!yc$b!|Z5!shC!#V|'4GO2!se'!#VvUf0!+$4'Yf!#o1$!#Vn7!xa&5!xa-!vw>!wp&GQ8i!s/$EQ7F!w30!#EJ=!#BY-!s/&HQ8}!#Az>L!#CG&|Q8~!sM+S9c!#C/&!s/R!#B[9S9d!#B^8!#AH$f2Q96!#B:$!#AOh!#aT'!#@P~Q9;O3S9eQ5eQ!#Vg/GO2S9fQ!#V\$g!#?HHf!#=R/O7S9h!u2w8s!t6$!tcO!vj+O7S9i!#;|Y!voA!#Z0$ZO2!t>$!vc%!+4`%2S9j!#DK'@!x?y!v3&8!v3Ie!v34k!#Vgf;!#C='l!#4yH!#i~%!zK$3DQ9jO3S9m!#5#'!#?/\!#?#/!#>\:0!#=H-5f3O2Q!#>L+5!#=g02!#VG%nQ!#>I+2!#=,%Q1SQ3Zf4!#=w$!sZ,4!#>C$8!#>C'8f6O2f4!#W/,7O2S9o!#6^%1\f6f7O2!#=hK!#=VCf0Q3`!#=+,!#=$,!&zc%!#gn%!#<~11o!#<~$!#WA6!#VED!#8&:!#Sh$52O2!s7%g023;S9!&|K$23dQ1BQ2VO2S9qQ9GO3!#8/&p!s+$qQ9E!s:,F!#8:%!#8>,r!t>:1!t>'!s7'0!s7+9L!#9R7!sq+!s/J!#T]O6f2!#Ss%6O2S9s!#T>?8O2f8!#Tt93!sJ&!yZ$t!#hvE!#5/X!#8x$jg024MQ!#5@'2VO2Q9A!u]$5eQ3H!#57'Y!#57E!#8fD!#7Kw!#3u%!#7C$1!#7C'u!#63G!v#&uQ5dO3!#e-/!#NFr;O6S9v!#:vF!#OqM!#80D!tsQ<O6S9w!#9^F!#Qf{=O6Q!#w`/!yA{VO2S9x!#<IHxQ5eQ!yi+!w^F!#;qI9mQ8vQ!#y_'!#Sr4!#;kZi2G4__x6!s4$Gi2H4__x!'Nl$Hi2I4__x8!s4$I!#<=%B!#T>+!s+$F!#8ZG!$$/%\f1Q3[Q2V!#lC%2z!#;|28f5!#TO$6!#T%%y!#<^$6!#SD$!#TL&nQ3cf7!#m=,7!#<~/!#lS'Q1\f!$A}'O2f!+Mk&f=Q1Sf9!#Th35!#=K$<!#=K'<f9O2!#>M%!#T1%Q1\f=f:!#TI/B!s>&7!#>g%z!sB,!t^&>!tv%>f:!#>?,=!ts+:f;O2!#T~`!#>THG!s+$H!s+$I!#>f$!s+$!#U>2!#U+'3o!#o#-3e!#?-/!'Fd%!$?m$!#?<2\!#?<0n!#UA:U!#?P&F!#PV5JQ8hQ5rQ3aQ7I!#UH13b!'<n%3Hmc!$$XL!s%%!#O7:!s+/Of6!#~T8!#j{/!sg8s!sa06!#jq8!#=K[9B!#5-W9j!#V}+3^O2S9{!#=P'X!#4^G!#P|_uO3S9|!#P|+9A!#Pq%}!#6\HA!#Pq1!t|w!#hR%!t`PQ!#;%b!#eNC!va$3DQ5dO3S9~Q8vQ!#Pd'!u~\!#j}C|!uTR!#<BB8v!#;b+!#;>H!#^+-7H!#^+'S:0!#P-iG!#:u5!#:l>Cf!$ta$Sf1!|P$!#Np$Q9\Q!#g8$;!#7v%!%wd,!#OY%9`Q9oQ1Yf6!u@$!#7uo!$#p23aQ3nQ3l!#ei<!#7_-!#7R:!#Oh'?!#7>5MQ8g!s/$KQ7L!#e`3!#8x&mc!%&w$ep+03U!$#xR!s%%!#a$:!#ac'8|!#aZAK!#b46~!#PM-:1!s[&!s/S!#}B[sf7!#9QZt!sa05!#9QrX!#9QXuQ5eQ!#9F,Y!#4HG!#{oD!#zF[v!#:5Gj!#O8+!#I,M!#y][w!#5FC5e!#8%O!$7;+!#5j0!#5leH!#5r5B!#IiICf7!#5~%2!#5~$8!#H707f4O2!#_4,7!#IT-zQ!#Im+!++B&f<!#6X%!'[:,!#`529!#I4$:!#I4$9a!#v%&Cf?Q9^!#HD'!,:p%7!#7-N!#H'T!#v==p+03eO2!#7MT3e!#7R<!#Go-!#v96PQ8f!s/$NQ7O!#uTb!#Za+!$P{J!t:&5jQ!$P`6!#9''d!%<z'dp+03T!#w[~!#w[V1X!#vq+!#@RO!#x7+!#wPX!,5=&Yf!#z{$!vb:!|''!v`$!vg=!y&&SQ8e!s/$QQ7R!#=[2!$g2%1[!sm%!z>$S!wV~!wVO!#DC'1[!#DC,2!wY-:2!w/VYf0!,94'Yf1!ur%!w/77K!v1;!vx&WQ8d!s/$TQ7Vp+03P!v}&!vGX!#<h@~!z]-^O2S:3!#H2\U!vm-4!v`C!t@$SQ1\f!'mU,!,<;%Yf1!$ie$:5!v`/!%Xu$b!v0$O2!vW6ZQ8c!s/$XQ7Yg0250S:6!t7%g025^!s1+6SO3S:7!$ap$:8Q3Lg0278g027!u{$9O4S::!sq$]Q8b!s/$[Q7\!#F&7a!u+$p!%Iy&N!#3}~!#3}P!x;+!{B/4!#3KZ!,E>$!wY1!{;,Q!uw;!wb&`Q8a!s/$^Q7_!#357`Q1`!vf%`p+03O!#35~!#35W`!{F-;!vq/;!#35Z`!#35,`!#35:T!v1;!vx&cQ8`!s/$aQ7b!vEy!#3J@<Q!#~R-!$gv0!#U,B!$+l+D!#Zn$:<!#;2XQ1SQ3V!$hS0Q3cf1!#g2$:=!v}:3X!#Ak&Hsp!}q~!}qR!#oa6!s]@:<!#lT1!$7:X!$WR':=!$g'<3W!vR<!zR&eQ8_!#70&dQ:8Q:9!#7J+^Q!#6Z%kQ8]!s/$hQ7jQ!#7Q&Q:7Q7gO4!sZ,oQ8\!s/$mQ7n!sN1l!sN/sQ8[!s/$qQ7r!sN1p!sN/wQ8Z!s/$uQ7v!sN1t!sN/{Q8Y!s/$yQ7z!sN1x!sN-80Q8X!sN$}Q7~!sN1|!sN/4Q8W!s/$2Q83!sN081!sN/8Q8V!s/$6Q87!sN15!sN/<Q8U!s/$:Q8;!sN19!sN/@Q8T!s/$>Q8?!sN1=!sN/DQ8S!s/$BQ8C!sN1A!sN/HQ8R!s/$FQ8G!sN1E!sN/LQ8Q!s/$JQ8K!sN1I!sN/PQ3!s/%NQ8O!sN1M!sN'!%ISV!s$,!$y2-g028DS:>!%I_%g!%I_Nd!%I_1d!%I_B!%IjJQ!%I_-!%]<0!%I_K:?Q5FO2S:!,W'$Q:@!}y$O2!$|$/:>Q:?Q5GO2S:!+F3%:A!sO>HO2S:B!sO&B!sO>IO2S:C!sO&C!$DO$!sO8JO2S:D!sO&D!sx>KO2S:E!sO&E!#fC$!sO8LO2S:F!sO&F!sO>MO2S:G!sO&G!,Fg6!sO&NO2S:H!sO&H!#IO'!sO5OO2S:I!sO&I!#G'$!sO8TO2S:J!sO&J!sx>UO2S:K!sO&K!sx>VO2S:L!sO&L!,\`-!sO16|O2S:M!sO&M!w7=2cQ6|O1S:!ut$O!sW&O!tQ=2cQ:NO1S:PO2S:Q!sW&Q!uS=2cQ:PO1S:RO2S:S!sW&SQ7i!sW>RO1S:!v]$U!sW&U!sWATO1S:!v<$W!sW&W!sWAVO1S:XO2S:Y!sW&Y!sWAXO1S:ZO2S:[!sW&[!sWAZO1S:\O2S:]!sW&]!sWA\O1S:^O2S:_!sW&_!sWA^O1S:`O2S:a!sW&a!sWA`O1S:bO2S:c!sW&c!sWAbO1S:dO2S:e!sW&e!sWAdO1S:fO2S:g!sW&g!sWAfO1S:hO2S:i!sW&i!sWAhO1S:jO2S:k!sW&k!sWAjO1S:lO2S:m!sW&m!sW'!%NOV!s$,S:neQ:neg029IQ:?Q4sQ74g02:SS:oQ1BO2S:pQ77Q!s4$Q5FQ7;O4S:qQ4sQ!s@0G!s@&r!s@4H!s@&s!s@4IQ4GO4S:t!s@4J!sZ&u!s@4KQ7HO4S:v!s@4L!s@&w!s@4MQ26O4S:x!s@4NQ1[O4S:y!s@4OQ7UO4S:z!s@4T!sZ&{!s@4U!sZ&|!s@4VQ1`O4S:}!s@36|!u`&~!s@3:N!st%;0!s@4P!tP%;1!s@4RQ7iO4S;2!s@4T!s@&3!s@4V!s@&4!s@4X!s@&5!s@4Z!s@&6!s@4\!s@&7!s@4^!s@&8!s@4`!s@&9!s@4b!s@&:!s@4d!s@&;!s@4f!s@&<!s@4h!s@&=!s@4j!s@&>!s@4l!s@&?Q36Q:pO1S;@!#@j<!s$ES;AO2S;BeQ;BQ5rQ1!%9C+Q!&0j,Q2df0O4S;!#@&%;C!#:>%S;!#jz$!%Z;$!sc;!%2a$!sh%!#?r%;E!sh+F!sh%S;G!sk@e!sf%!#?7%;!#?7&S;I!sf'J!%?M$;KO!,p~$2;2S;LQ2xf0O2Q;DepB0123Q5rQ;GQ;KQ1BQ;Lg02<K!+Z5%!sO%F!sO/J!#al%;LQ!+Z\'!sM%I!sM'!#G~&!u52g02=jS;M!#GK%i!#GKNf!#GK1f!#GKBe!s1,dQ!#Ga=Q!#GK-!#Gj0!#GKK;N!x~%3S;!#@o%;O!wT&!x{9;MQ;N!xu-3S;P!s_&P!s_Ge!sZ%!#AS%;Q!sZ1!#9k&S;ReQ;Reg02?0!w;&h!w;Oe!w;2e!w;C!w0@!w#-!w;0!%n`0!w;KQ!~h22dQ1[!s=6!%PA%!sB8e!s=%!#38'2S;SeQ;SQ1hg02@:!&%x%gQ;NQ36!#<i$ADS;TQ1qO2O1S;UO4S;VeQ;Vg02BKp,2fxQ1Eg02CXS;WQ5N!uS$qQ3M!s/&1t!s/33MQ36Q1q!$'<+S;X!s9$>Q75O1O1S;YQ78Q;AQ;Up+03j!wC'!x,Ag!x,2g!x,Cf!s1,!|M@!x,0!xL1!x,>S;ZQ4u!x-%Q1g!&Ec%hQ1jg02DfQ5QQ1kO1S;[Q4sQ75Q4}!%UE%!s4$5Z!s/&6}!sF-f!sF+4}Q2g!sT,!&;b%!sY&s!s/'t!sT-k!sb/4~!sT,m!s/'n!s/'o!s/'p!s/&70!s/'!s\+q!s/'r!s|,58!t2/59!t2,y!s/'z!s/'{!s/&!u_+5S!s/372!s8'W!s\'u!s/'v!s/'w!s/'x!zs$5!%e9V!s$1S;\Q36g02F0S;]O1Q:RQ!|Z%!#E@'!#E/'!#Dv'!#De'!#DT'!#DC'!#D2'!#Cy'!#Ch'!#CW'!#CF'!#C5'!#B|'!#Bk'!#BZ'!#BI'!#B8'!#B#'!#An'!#A]'!#AL'!#A;'!#A&'!#@q'!#@`'!#@O'!#@>'!#@,'!#?t';?!s/&!#4;-7i!#4;<!sB8e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=84~!s=850!s=9!u\952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!#H$`!s$cQ36Q;TO1!#<x$Q;TQ;TO2!s6%!s>-!s%&5Q1BO2Q:oO2Q75O2O1O9S;^Q5pQ3L!#=`$G7S;_Q38!&A5$2S;`Q77Q!s9,Q!sU$O4S;aO2Q1pQ;`g02HAQ1EQ!#=q$3MQ;XQ;Yg02ICQ1g!#=;$g02JPQ1BQ;ZO2Q;UO5Q!&BB&8Q;aO3dQ3Ng02K0S;bQ16f0O1Q16f1!,`7$1pQ16f2O1f1f0O!&Xb$Bg02KNS;cf3f2O2Q!s/$1O2O3S;d!#p]$!sN%Q;c!-GJ$!s/%0O2!sh&6f3O1!sA$!&Z6%S;eQ;d!sB&4O1!t$$!sB&g02L8f2!tO%f0n20010!s#$12!s-%0i2J2b!%LD$Ji2K2b!&L<$Ki2L1n!s1$LS;fQ!uW4;epB112J!s+$K!s+$LS;gf0Q1;Q1iQ3tQ1gO1S;h!&J0&gO!&J0&;c!sK%!uT$Q1;Q;hO2O3dO4i2M1HpB212M!-RZ$!u1$L!&^M-g02L\S;i!#G-%k!#G-Nh!#B#1h!#B#BgQ!#B2H!#B#/!#GX0!#KCLjg02MbQ;^O1S;k!yJ%CQ1o!vT$qQ!-Ms$2Ngg02P0Q78g02Q9O2Q;kO2O2Q1tO3S;l!&+x%!&`S'm!&`S4!vd%R=S;!&J:&iQ;jQ;^O4!&bK4k!#Cf%i!&bK2!&-E$!u+$SB!u+&nO2O1g02TES;oQ;j!s_$g02UM!sG&pO3!&b|%!#LI$!yx$1O!&g>0!xK+l!xKOi!xK2i!xKCh!xVJ!xK0!#Gk0!xKMqQ!xA0!wn5n!wn8Q!wi+jQ;q!wi:l!wi&j!wi:qQ!w_%Q;oQ;q!ss&!wP9!&hG@m!t7&k!&hG8k!&hG5!#J:$!w&%!&HY$f!&HY,!&hG9o!&hGD!y?1n!y?Ok!y?2k!y?Cj!s1,i!yU?!y?0!y^1!y?Mr!y?B40!y?BlQ;r!y?:!'u&%3l!y?:r!y?/r!ss&!y?3!w?0o!w?Ol!w?2l!w?Ck!wJJ!w?0!~&1!w?MsQ;kf1!w?6v!#=:$!wE&1!wEBmQ;s!wE:!,3C%3!,3C1!&Dc&;s!wE/s!ss&!wE1!}V@41!t/&o!}V9o!}V6m!wO$!w3%!}V%j!}VD43!}VD!y7'41!y7On!y72n!y7Cm!s1,l!yM?!y70!yV1!#]>K;kf3!y486!y4-4!y4A4!#`M%42!v5Oo!v52o!v5Cn!v@J!v50!|p1!|FMt!{T94!'vO%4!'vO14!{T't!{T/t!sP%!{T4!w347!w3-5!w3B1!w3&3!w3N40!w31!s6/!w39o!w>J!w30!za1!w3Mu!w3:!,=x%4!,=x1!&PJ&;u!w3/u!sP%!w30!#3_@5!t,&3!#3_7!s=&!#3_/41!v[$!v?%!#3_$n!#3_D!xL$S;v!#>:@!y$19!#M=$v!xw>4!xw&6!xwO3!xw23!xwB42!s1,1!s1,0!y@4!xw0!yI1!xwMw!xw:!'un%4!'un18!xw'w!xw/w!sP%!xw2!vW-5!vW&7!vWO4!vW24!vWC3!vbJ!vW0!},1!vWMx!vW:!,ED%4!,ED1!&Y$&;x!vW/!{{&!vW-!|NA9!t'&7!|N97!|N6!vY%!v=%!|N$42!|NE;!#=/D!xI'7!xI&9!xIO6!xI26!xIC5!s1,4!x_?!xI/!xh2!#=7L!xF8!'tb%4!'tb1<!xF&!u{%:!u{O7!u{27!u{C6!v-J!u{0!{p1!{FMy!zf/y!up%!zf0!v?3!,Kw%4!,K`$S;z!vB+=Q3t!#r%%{!sH,O3S;|f0!#~a&!su$!s[3!vw+;!vwO8!vw28!vwC7!w&J!vw0!z;1!vwM}Q;[!vw+}!v-%36Q;]!&_i$!v|:<!v|&:!z=1>Q!vq%!s=%!}h'ef0O1Q;|Q;fQ!#_2'lQ;{!#_&&k!#_&2l!#_&+{!#_&%!#^}$!~x'!/+j$k!#{P$VQ!s4%O2dO3Q;{O3Q3QQ1<Q;{!sS$!u33!'tc%4!'tL$S;~!u6+@!#4S$!'te&i2N1b!y$$Nf1Q1lf0O6!su5=!su&;!v&1?!#5\%!s=%O3g02W4!#6K=?!sm&=!#6K8=!#6K5!yu$:!wz%!#6K$8!#6K+S<0!#6N:A!#6N>f@Q5r!{g'!v9-!tV&!'wy1@!tQ,!tN&!tV$!'wy,S<1O5S<2!tY1vfB!#Fq,!'x,5S<3O2f0Q5rQ<2Q<3Q5r!,H}7f@O5S<!'$H/f@!&}E$<5!&ys$!,&[$S<6!sK3vO2S<7Q!&|=&4!/6s,!sX%8!sX3xO2S<9!s}&8!sK%:!sH0~O2S<;Q3tQ<1O1S<<O3S<=O2S<>O2S<?!&KR$!sX-4:O2S<@!',p9f@!',m$<A!',m$<B!sD3?O2S<C!',j/<D!sK3AO2S<E!',g$<F!sD3EO2S<G!',d$<H!sD3HO2S<I!',a$<J!sD3MO2S<!'#y$!',^$<L!sI3OO2S<M!',[$<N!sD3RO2S<O!',X$<P!sD3VO2S<Q!',U$<R!sD3YO2S<S!',R$<T!sD3]O2S<U!',O$<V!sD3_O2S<W!',L$<X!sD3cO2S<Y!',I$<Z!sD3fO2S<[!',F$<\!sD3jO2S<]!',C$<^!sA0lO2S<_!',=$<`O2S<aO2S<bO2S<!tA$dO2S<eO2S<!t2$gO2S<hO2S<iO2S<!t$$kO2S<!so$mO2S<nO2!#5E%!|Z%>!+kt$1<!tG%f0!yp-!#4z$p+01HQ<@f8Q4:Q3L!#kM$Q4:Q4sQ1oQ3~Q36Q1!'BE$<o!#^^$O6!}A$BQ<n!t=3<!t=14=!t7/DQ<Af8Q4<!t7-<Q!s|2DQ<m!s|3?!u;5!{F&!t',@Q<Cf8Q4?!t'-?!t'3FQ<l!t'3A!u%2D!s|'f{Q<Ef8Q4A!sy-A!sy3HQ<k!sy3E!sy2F!sy+wQ<Gf8Q4E!sy-E!sy3JQ<j!sy3H!sy2K!sy+sQ<If8Q4H!sy-H!sy3LQ<i!sy3M!vt3!}m&!s~&oQ<Kf8Q4M!s~-M!s~3NQ<h!s~3O!ty2P!sy+kQ<Mf8Q4O!sy-O!sy3PQ<g!sy3R!sy2T!sy+gQ<Of8Q4R!sy-R!sy3RQ<f!sy3V!sy2W!sy+cQ<Qf8Q4V!sy-V!sy3TQ<e!sy3Y!sy2[!sy+_Q<Sf8Q4Y!sy-Y!sy3VQ<d!sy3]!sy2^!sy+[Q<Uf8Q4]!sy-]!sy3XQ<c!sy3_!sy2a!sy+WQ<Wf8Q4_!sy-_!sy3ZQ<b!sy3c!sy2d!sy+SQ<Yf8Q4c!sy-c!sy3\Q<a!sy3f!sy2h!sy+OQ<[f8Q4f!sy-f!sy3^Q<`!sy3j!sy2k!sy+KQ<]f8Q4j!sy-j!sy/!sp2l!sp2m!sp+JQ<_f8Q4l!sp-l!sp-O!$k0B<4e!u7$6Q<?!tE23s!#5]3+04:!#5]0dQ<5f8Q3s!tO,3s!v<38Q<>!t'3v!~l5\p!#F2$!#A?-!t8,`Q<7f8Q3v!t8-v!t83:Q<=!t83x!u=79!t'1\Q<9f8Q3x!t'-x!t'-g02WNQ1<Q<;!#NL/>!#NLN;!#NL1;!#NLB:!s1,9!s1,8!s1,7!#NL5!#Nv0!#NLJg02WlQ;\Q3~!uh$1Q<<f<Q3~O!'PO$<Q<<!w+$!v~+3tQ<0O1S<p!x689!x67!sq'pO!#N4$<Q<pQ<pO3eQ1vfA!tK$f0O6i2O1ApB212O!zh,2e!#I>$f:f1g02Y1f1Q<oQ1sQ3Nf0O5O2i2P2Hr!t9$P!s+$0!sb%i2Q3Hms!sw$Q!#O4$i2R4__rc!s4$!/R-$Qi2S4Hinv!s4$Sf1f0O2n211100001012!$1a%!sF$Mi2T3Hf!t<%T!sSEU2H!t5%U!sRC!s+$1!sL'0!sL-123000i2V1e!u-$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpin!uy%Zi2[4Hsc0!s4$[i2\3Hs!v$%\i2]2K!#NM$]i2^3K2!s3%^!t^+0!uX;_3K2!$4Z$_!v,E`3K2!s3%`!u`7!sS1a3K3!t$%a!sSEb3K3!s3%b!sSEc3K29!s3$c!sSEd3K2!%oI$d!sSEe2K!%p'$e!sREf2K!%pe$f!vWEg2K!&F5$g!s~Eh3K1!tS%h!t#Ei3K1!tT%i!sSEj3K1!~2%j!sSEk3K1!y\%k!u&El3K1!xZ%l!sSEm3K1!s3%m!sS=i2n2P!sy%ni2o3P2!v2%o!{9Ep3P2!v2%p!t[Eq3P2!&JP$q!sSEr3P2!x6%r!sSEs3P1!sS%s!sSEt3P1!tU%t!sSEu3P2!x6%u!sSEv2HK!s2$v!w3?w6USTRM!%44$wi2x!s6%1!s6$xi2y5UWIN!s5%yi2z4UPB!s4%zi2{3US!s3%{i2|3US!sm%|i2}5Htt2'!s5$}i2~3Hf!#82$~i303HfSpB0130!xBD313_H!x|$31!uiD323_H!s3$32!sSE32_H!sR$3!v>>344Hcf!u>$34i354Hmc!s4%5i364Htt!s4%6i374Hsp!s4%7i383BLd!s3$!v2%M!s2%i393BLc!s3$9i3:3TDl!s3$:!sR,39!s8%i3;3Cpb!tr$;i3<5C594!uU%<!vWE=5C593!{u$3=!v+E>3C!#3V$3>!sSE?3C!tW&?!sS?2124i3@3_H2!sS$@i3A3MP!s`%A!t5EB2M!y>%B!sRCp!y7Hp!y0Hp!y&B!tl'C3Har!sS$C!syG2\!sL'1!vI:!tG%i3D3HD!vB%D!tTEE4HPB'!sT$E!sTEF3HS!sS%F!{[?G3HL!{0%Gi3H3Hpd!sZ$Hi3I3Hb!zP%I!zAEJ3Hbv!sS$J!sS=i3K4HBI!t=%Ki3L5Plens!s]$Li3M4Plen!s4$M!t@EN3Pdl!sS$N!sSEO3Pfc!sS$O!sSEP5Pb!#EC%3P!uD?Q3HP!uC%Qi3R3Hmx!sZ$Ri3S3Hm!u@%Si3T3Hk!#5-$Ti3U3Hkm!s3$Ui3V2Hk!s2$Vi3W3Hn!uF%Wi3X2H!t}%Xi3Y2H!sq%Yi3Z2HD!s2$Zi3[3HAG!s3$[i3\3HPu!s3$\!uWE]2HB!sR$]!zf+!sR<^2!u?&^i3_2!uX&_i3`1!u0%`i3a2!u/&ai3b1!u-%!#p0$Li3c1!xN%ci3d1!uo%di3e2m!{]%ei3f4reg!sK%fo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition X2 (s : deflate_state) : word := if 15 <=? ds_bi_valid s then ((waddr! (AddrU.f_send_tree + 0x778)) : word) else ((waddr! (AddrU.f_send_tree + 0x854)) : word).

Lemma r36a : forall regs m0 m s n c nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s -> MREGS regs n c nl cnt -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 0 <= cnt < 200 ->
  sb_room PBL s (BL 16) ->
  let s' := send_bits s (BC 16) (BL 16) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x698)) : word) m s6u_rom) (mkst R (X2 s') m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m' s'
    /\ (XREGS R n c nl cnt s'
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HUB HbC HbL Hmc Hsp.
  intros regs m0 m s n c nl cnt (HB & HPu & HAG) HM Hn Hc Hnl Hcnt Hroom. cbv zeta.
  open_br HB HPu. mregs HM. kd HK.
  pose proof (HbC 16 ltac:(lia)) as Vfc. pose proof (HbL 16 ltac:(lia)) as Vdl.
  assert (Efc : pb (ds_bl_tree_fc ds) 16 = BC 16) by (apply pb_small; lia).
  assert (Edl : pb (ds_bl_tree_dl ds) 16 = BL 16) by (apply pb_small; lia).
  assert (Hchk : zaluw ALU_SRL (pb (ds_bl_tree_fc ds) 16) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (apply srl_check0u; lia).
  unfold sb_room, Buf_size in Hroom. unfold X2.
  destruct (Z.ltb_spec (16 - BL 16) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - assert (Ebv : ds_bi_valid (send_bits s (BC 16) (BL 16)) = ds_bi_valid s + BL 16 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid; reflexivity).
    rewrite Ebv. destruct (Z.leb_spec 15 (ds_bi_valid s + BL 16 - 16)) as [C2|C2].
    + run 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false]
          [RVal (EApp1 2 (ELit 16)); RVal (EVar 35); RVal (EApp1 1 (ELit 16)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33)]
          (MP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; cnt; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold XREGS; split; [kregs HR Hfr|]; repeat split;
              first [ rb_flush (26%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | bv_flush (25%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl)
                    | bv_flush (8%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
    + run 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; true]
          [RVal (EApp1 2 (ELit 16)); RVal (EVar 35); RVal (EApp1 1 (ELit 16)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33)]
          (MP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; cnt; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold XREGS; split; [kregs HR Hfr|]; repeat split;
              first [ rb_flush (26%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | bv_flush (25%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl)
                    | bv_flush (8%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
  - assert (Ebv : ds_bi_valid (send_bits s (BC 16) (BL 16)) = ds_bi_valid s + BL 16)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid; reflexivity).
    rewrite Ebv. destruct (Z.leb_spec 15 (ds_bi_valid s + BL 16)) as [C2|C2].
    + run 80%nat [false; true; false; true]
          [RVal (EApp1 2 (ELit 16)); RVal (EVar 35); RVal (EApp1 1 (ELit 16)); RVal (EVar 47)]
          (MP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; cnt; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold XREGS; split; [kregs HR Hfr|]; repeat split;
              first [ rb_keep (26%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | bv_keep (25%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl)
                    | bv_keep (8%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
    + run 80%nat [false; true; false; false]
          [RVal (EApp1 2 (ELit 16)); RVal (EVar 35); RVal (EApp1 1 (ELit 16)); RVal (EVar 47)]
          (MP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; cnt; ds_bi_buf s].
      site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
        ltac:(split; [| fr_weak Hfr]; unfold XREGS; split; [kregs HR Hfr|]; repeat split;
              first [ rb_keep (26%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | bv_keep (25%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl)
                    | bv_keep (8%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ]).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma r36k : forall regs m0 m s n c nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s -> XREGS regs n c nl cnt s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 3 <= cnt < 200 ->
  0 <= ds_bi_valid s <= 14 ->
  let s' := send_bits s (cnt - 3) 2 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x854)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n c nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HUB Hmc Hsp.
  intros regs m0 m s n c nl cnt (HB & HPu & HAG) HX Hn Hc Hnl Hcnt Hbv. cbv zeta.
  open_br HB HPu. xregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run 60%nat [false; false] NoReads XP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 60%nat [false; true] NoReads XP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma r36f : forall regs m0 m s n c nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s -> XREGS regs n c nl cnt s -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 3 <= cnt < 200 ->
  15 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s (cnt - 3) 2 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x778)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n c nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HUB Hmc Hsp.
  intros regs m0 m s n c nl cnt (HB & HPu & HAG) HX Hn Hc Hnl Hcnt Hbv Hroom. cbv zeta.
  open_br HB HPu. xregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  assert (Emod : (cnt + 65533) mod 2 ^ 16 = cnt - 3) by (rewrite (mod16_up (cnt + 65533) (cnt - 3)) by lia; apply Z.mod_small; lia).
  assert (Hchk2 : zaluw ALU_SRL ((cnt + 65533) mod 2 ^ 16) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (rewrite Emod; apply srl_check0u; lia).
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run 120%nat [false; false; false; false; false; false; false; false; false; false; true; false]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 120%nat [false; false; false; false; false; false; false; false; false; false; true; true]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).

(* [comment removed for export] *)
Lemma r36b : forall regs m0 m s1 n c nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s1 -> XREGS regs n c nl cnt s1 -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 -> 3 <= cnt < 200 ->
  sb_room PBL s1 2 ->
  exists R m',
    msteps s6u_segs (mkst regs (X2 s1) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m' (send_bits s1 (cnt - 3) 2)
    /\ (GREGS R n c nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HUB Hmc Hsp.
  intros regs m0 m s1 n c nl cnt HC HX Hn Hc Hnl Hcnt Hroom.
  pose proof HC as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold X2.
  destruct (Z.leb_spec 15 (ds_bi_valid s1)) as [C2|C2].
  - exact (r36f regs m0 m s1 n c nl cnt HC HX Hn Hc Hnl Hcnt ltac:(lia) ltac:(lia)).
  - exact (r36k regs m0 m s1 n c nl cnt HC HX Hn Hc Hnl Hcnt ltac:(lia)).
Qed.

Lemma e_arm : forall regs m0 m s n pl c nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m s -> DREGS regs n pl c nl k mx mn -> 0 <= n <= mc -> 1 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k -> mn <= k + 1 -> k + 1 <= 138 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (* [comment removed for export] *)
  (c <> pl -> 3 <= k) -> (c = pl -> 2 <= k) ->
  let cs := (if negb (c =? pl) then [(BC c, BL c)] else [])
              ++ [(BC 16, BL 16); ((if negb (c =? pl) then k else k + 1) - 3, 2)] in
  sbs_ok PBL s cs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_3.FXG.Walk.CI m0 m' (sbs_run s cs)
    /\ GREGS R n c nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB HbC HbL Hmc Hsp.
  intros regs m0 m s n pl c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hk1 Hmn Hmx Hpl Hk3 Hk2. cbv zeta.
  destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb app sbs_ok sbs_run]; intros Hok.
  - specialize (Hk2 Ecp). subst pl. destruct Hok as (_ & Hr1 & _ & Hr2 & _).
    destruct (ep_blk regs m0 m s n c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hk1 Hmn Hmx) as (R1 & Hms1 & HM1 & Hfr1).
    destruct (r36a R1 m0 m s n c nl (k + 1) HC HM1 Hn ltac:(lia) Hnl ltac:(lia) Hr1) as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2).
    destruct (r36b R2 m0 m2 _ n c nl (k + 1) HC2 HX2 Hn ltac:(lia) Hnl ltac:(lia) Hr2) as (R3 & m3 & Hms3 & HC3 & HG3 & Hfr3).
    exists R3, m3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HC3|]. split; [exact HG3|]. frc3 Hfr3 Hfr2 Hfr1.
  - specialize (Hk3 Ecp). destruct Hok as (_ & Hr0 & _ & Hr1 & _ & Hr2 & _).
    destruct (ec_blk regs m0 m s n pl c nl k mx mn HC HD Hn Hc Hnl Hk Hkm Hk1 Hmn Hmx Hpl ltac:(lia) Hr0)
      as (R1 & m1 & Hms1 & HC1 & HM1 & Hfr1).
    destruct (r36a R1 m0 m1 _ n c nl k HC1 HM1 Hn ltac:(lia) Hnl ltac:(lia) Hr1) as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2).
    destruct (r36b R2 m0 m2 _ n c nl k HC2 HX2 Hn ltac:(lia) Hnl ltac:(lia) Hr2) as (R3 & m3 & Hms3 & HC3 & HG3 & Hfr3).
    exists R3, m3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HC3|]. split; [exact HG3|]. frc3 Hfr3 Hfr2 Hfr1.
Qed.
End Walk.
End FXG.
