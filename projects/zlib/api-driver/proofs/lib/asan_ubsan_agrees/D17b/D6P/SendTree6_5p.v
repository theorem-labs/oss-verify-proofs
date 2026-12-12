(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p CompressBlk6_1p SendTree6_1p SendTree6_2p SendTree6_3p SendTree6_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6_5p () := KReplay.lz_vm "#$,KI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<3sub!sC=add!s~@2!sD=8positive03!t-<6of_natC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t]>N!t]I1!sKG2I45stdpp9bitvector;definitions2bv00!xZ<6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P<SendTree6_1p2CI!sxr5HREGSC<!s{n5p3FXG4Walk3BND!wQ25Logic2eq!v;^!wI@3Len!uF{2OK!vI|FINK!{?D!|/-!vl-4True01!ul|SLK!#6:?1C!td79False_indC4!#3k%9micromega;ZifyClasses7rew_iff!sMB5mkrel!t988iff_reflK!z';1!t'Eapp!#5d;>pow_pos_nonneg!#8;=t!#7X<powI!x,=!#98<:pow!tG&!wN<4list01I!u\5:ZM!ug,!t#$!y1$!#5z=!sr%0K!sr56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eK!#=l/!u|3uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!st8!sI23!sIE2!sIE1!u,D3Op203K!v`A1K!#<zB2!vbF3!x5<8B!sJ&!sH6!{b-CZ!sT$Checker_sou!xj?bool00K!sFA1!t@A=!t@0C!{Z<4f!zE5!~w%5False!tV>3na!|]$!sb63and!#<Qm9TreeModel5tsize!#9bz9BND_facts!#>v8or!#Hx3!uf&not!#G6?3!x\=prod!x\?!sF$!#<M{4cnts!t'{7L!vl%!|qF5!tR|OK_step!#Mx;4and!#LX=lt!sC>eqb!{Kl5Trees;tree_counts!|NmSend!|N$6sbs_ok!t$v8st_call!u+w7sbs_run!#B]8eq_ind_r!sD86!sD%!#L#q8PURE_!#Ib}7CI_PURE!z934Znat5Nat2Z8inj_succ!sJ>9i!#Dc'!#IT?4BvWf!v^27Sumbool?s!s-%_of_bool!#4x16Specif7!sL&!#:VC2!}?<9andb_pro!#G0<6ltb_!#Fd=6eqb_eq!x\r6h_cont!#4tE6!#@DH1!#GpA!#?z6!#Gp:2!tAD5Psatz!tjF!sO&!#Cj>3Pol!#BzE!sp&!u>O!#FJF7!v}I5!#UL9x00I8!y0Z6CatSim6msteps!#YRb2DP5DPImg5psegsC!td[8PropExec4mkst!{]e6Segs6p7s6p_romC9!swZ2E19SymEx2Tac6reg_in!#\&rCLOBI!vXfgetr!#7mz8FIN!#?d$!t/z5latchK!#HR;!#JD+4Bool!s'$>andb_f!#Xn$ff!#6k@ge!sF<7eqb_n!#6lvemit!yEsD!#bI~@cnts_!#CA-!wX75proj1!#AVk6ZIface7arr_get!#cWx=ds_bl!uQ%fc!t2~!t2&dl!xgr3TGT!wT,5Lists7ListDef6repea!#?5=to!#nE$!#=D:negb!sD<3app!#G3u3bl!wNz7REP_3_6!#L{=eb!tIy9REPZ_3_1!#k^y;!t-$11_138!#3`rGREGS!#K#wblc!wR<8ltb_spec!#VX;8BoolSpec!#rhq2p7rep_arm!tk=eq!tkB7reflect!tjr4p5z_arm!#D{E:!sJ<!#e3$!#aOF2!u3p3p5e!vu$!#<?qtz_blk!wQ<:comparison!#N|=!sL/2!#Sq;sy!u4s7tn!u5$!#6e<fs!#>kr6cntsnz!tA=snd!#AM@sy!|'Brefl!#V;{SL_step".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.PURE PBL ds).
Local Abbreviation GI := (SendTree6_1p.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6_1p.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6_1p.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6_1p.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.KREGS S sp t mc).
Local Abbreviation HREGS := (SendTree6_1p.HREGS S sp t mc).
Local Abbreviation DREGS := (SendTree6_1p.DREGS S sp t mc).
Local Abbreviation GREGS := (SendTree6_1p.GREGS S sp t mc).
Local Abbreviation stF := (SendTree6_1p.stF ds t).
Local Abbreviation FRAME := (SendTree6_1p.FRAME sp).
Local Abbreviation cnts0 := (SendTree6_1p.cnts0 ds t).
Local Abbreviation DP := SendTree6_2p.DP.
Local Abbreviation CIx := (SendTree6_3p.CIx F mem0 S p PBL ds).
Local Abbreviation cntsnz := SendTree6_1p.cntsnz.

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
            | rewrite zw_u; reflexivity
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.VB in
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.KREGS; repeat split;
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
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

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
(* [comment removed for export] *)
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SL (s : deflate_state) (n pl c k mx mn : Z) : deflate_state :=
  send_tree_loop (Z.to_nat (mc + 1 - n)) s t mc n pl c k mx mn.
Definition OK (s : deflate_state) (n pl c k mx mn : Z) : Prop :=
  send_tree_ok PBL (Z.to_nat (mc + 1 - n)) s t mc n pl c k mx mn.

Lemma SL_step : forall s n pl c k mx mn, 0 <= n <= mc -> 1 <= mn ->
  SL s n pl c k mx mn =
    (let nl := Len s t (n + 1) in
     if (k + 1 <? mx) && (c =? nl) then SL s (n + 1) pl nl (k + 1) mx mn
     else let '(mx', mn') := tree_counts c nl in
          SL (sbs_run s (st_calls s mn c pl (k + 1))) (n + 1) c nl 0 mx' mn').
Proof using .
  intros s n pl c k mx mn Hn Hmn. unfold SL.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite send_loop_S by exact Hmn. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  destruct ((k + 1 <? mx) && (c =? Len s t (n + 1))); [reflexivity|].
  destruct (tree_counts c (Len s t (n + 1))); reflexivity.
Qed.

Lemma SL_out : forall s n pl c k mx mn, mc < n -> SL s n pl c k mx mn = s.
Proof using . intros. unfold SL. apply send_loop_out. lia. Qed.

Lemma OK_step : forall s n pl c k mx mn, 0 <= n <= mc ->
  OK s n pl c k mx mn ->
    (let nl := Len s t (n + 1) in
     if (k + 1 <? mx) && (c =? nl) then OK s (n + 1) pl nl (k + 1) mx mn
     else let '(mx', mn') := tree_counts c nl in
          sbs_ok PBL s (st_calls s mn c pl (k + 1))
          /\ OK (sbs_run s (st_calls s mn c pl (k + 1))) (n + 1) c nl 0 mx' mn').
Proof using .
  intros s n pl c k mx mn Hn H. unfold OK in *.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) in H by lia.
  cbn [send_tree_ok] in H. replace (n <=? mc) with true in H by (symmetry; apply Z.leb_le; lia).
  cbv zeta in H. exact H.
Qed.

(* [comment removed for export] *)
Definition cnts (pl c : Z) : Z * Z := if c =? 0 then (138, 3) else if c =? pl then (6, 3) else (7, 4).

Lemma cnts_tree_counts : forall c nl, tree_counts c nl = cnts c nl.
Proof. intros c nl. unfold tree_counts, cnts. rewrite (Z.eqb_sym c nl). reflexivity. Qed.

Definition BND (pl c k mx mn : Z) : Prop :=
  (pl = -1 \/ 0 <= pl <= 15) /\ 0 <= c <= 15 /\ 0 <= k < mx /\ (mx, mn) = cnts pl c.

Lemma BND_facts : forall pl c k mx mn, BND pl c k mx mn ->
  (mx = 138 \/ mx = 6 \/ mx = 7) /\ (mn = 3 \/ mn = 4) /\ (c = 0 -> mn = 3) /\ (c <> 0 -> c <> pl -> mn = 4) /\ (c <> 0 -> c = pl -> mn = 3).
Proof using .
  intros pl c k mx mn (_ & _ & _ & E). unfold cnts in E.
  destruct (Z.eqb_spec c 0); [injection E; intros; subst; lia|].
  destruct (Z.eqb_spec c pl); injection E; intros; subst; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FIN (m0 : word -> option byte) (regs : bvmap 5 word) (pc : word) (m : word -> option byte) (s' : deflate_state) : Prop :=
  exists R m', msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0x544)) : word) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.CI m0 m' s' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.KREGS R
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).

Lemma FIN_step : forall m0 regs pc m R1 pc1 m1 s',
  msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R1 pc1 m1 s6p_rom) ->
  (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R1 r = getr regs r) ->
  FIN m0 R1 pc1 m1 s' -> FIN m0 regs pc m s'.
Proof using .
  intros m0 regs pc m R1 pc1 m1 s' Hms1 Hfr1 (R2 & m2 & Hms2 & HC & HK & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC|]. split; [exact HK|]. frc2 Hfr2 Hfr1.
Qed.

Lemma L_facts : forall i, 0 <= i <= mc + 1 -> 0 <= L i < 65536 /\ (i <= mc -> L i <= 15).
Proof using Hdl Hlen Hmc.
  intros i Hi. pose proof Hmc as Hmc'. split.
  - unfold Len. apply Hdl. lia.
  - intros Hle. apply (proj2 (Hlen i ltac:(lia))).
Qed.

Lemma CI_PURE : forall m0 m s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.PURE s.
Proof using . intros m0 m s (_ & P & _). exact P. Qed.

(* [comment removed for export] *)
Lemma latch : forall m0 R m s' n' pl' c' k' mx' mn' (IHn : Prop),
  (n' = mc + 1 \/ n' <= mc) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.CI m0 m s' -> HREGS R n' pl' c' k' mx' mn' ->
  (n' <= mc -> FIN m0 R ((waddr! (AddrP.f_send_tree + 0xa0)) : word) m (SL s' n' pl' c' k' mx' mn')) ->
  FIN m0 R (if n' =? mc + 1 then ((waddr! (AddrP.f_send_tree + 0x544)) : word) else ((waddr! (AddrP.f_send_tree + 0xa0)) : word)) m (SL s' n' pl' c' k' mx' mn').
Proof using .
  intros m0 R m s' n' pl' c' k' mx' mn' _ Hn HC HRg HIH.
  destruct (Z.eqb_spec n' (mc + 1)) as [En|En].
  - rewrite SL_out by lia. exists R, m. split; [apply mst_refl|]. split; [exact HC|].
    split; [exact (proj1 HRg) | intros r Hr; reflexivity].
  - apply HIH. lia.
Qed.

Section Level.
Variable m0 : word -> option byte.

Lemma level : forall f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m s pl c k mx mn,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.CI m0 m s -> HREGS regs n pl c k mx mn -> n <= mc -> BND pl c k mx mn -> c = L n ->
    OK s n pl c k mx mn -> FIN m0 regs ((waddr! (AddrP.f_send_tree + 0xa0)) : word) m (SL s n pl c k mx mn).
Proof using Hdl Hlen Hmc.
  ltac2:(KReplay.run1z (kr_t_SendTree6_5p ()) [] "#-\fp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000OQ!s-$10S11g001NS12g001jS13f0O2S14Q!s8$2HS15g002eS16p,2mcg003BS17g003`S18O1O2S19f!s,$:g004ES1;f2O1O2g004eg005QS1<g005oS1=g006TS1>Q!sb$1S1?O1S1@g0079S1AQ1<Q1>!s%4!sR&BO1S1CO1S1D!s7%EO1S1FO1S1GO2S1HQ1Gg007\Q!sp&CO1O1O1pB1!ut$Ig008>S1JQ11!s%/g009dS1Kp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2m0f6f5O9S1Lg00;6S1M!sO%2spp,1t!vB$f8f;f5f4f3f2f1O;S1NQ12f<!sC$O2S1Og00<KS1Pf7f6!sP%O5S1Qg00=gS1RQ11f7g00>AS!t&$dsp,1tf>O3O3S1Tg00?[S1Uf:f?f9f8!sl%O7S1Vg00A6S1W!ty%=g00BRS1XQ1FQ17!vt4=!s+'!s%+!sD/!w_$Y!w-%Z!vf%!s3%[!s3,!s9'\g00C5S1]O3S1^f<g00CQS1_f;f@f:!ts'O7O5S1`!wT%!s+Ai202mnpB1120i212mx!s2$1i221k!s1$2i231c!s1$3i242pl!s2$4i251s!s1$5i261m!s1$6i274reg!s?%7!t8181!t7%8S1ai291fpB0129!y1$4Q12Q1:Q1;g00DlS1bO1O2Q1HQ1IQ!y^4Q1LQ1NQ1OQ1QQ1TQ!wW$EKQ1`g00EjS1c!su$5Q19f@O2S1dQ1;Q!sz'2Q1dQ13O2S1eg00FQS1f!s~'2Q11f0i2:1x!tl$:!s9%!zz%G6Q12f1f0O2O1i2;1y!sJ$;!sP%S1g!t#$dg00GTS1h!s^$dO2!tJ'!t%$!s|'3O!sx$nS1iQ10!uP-;!s%$!sP-!s1-0Q!s|&;f0O1O2!tG'jQ1bQ13!sD'3O2O<O<f>O4Q!uY$HS!zU'!~?&k!s6$=!s%1!sB&lO1S1m!z0'nO2S1og00I;S1p!t3$k!vc&3Q1nO2Q!s<$g00IWQ1k!s9$S1qO2!xj/S1r!sX'kO2S1sg00J4S1tg00JP!s]%f1O3pB0!y@$<2Ha!uR$<S1uQ1sQ1t!sf'!t$/!sF$vp-0!wh+K4S1wg00KTS1x!w$$L@S1yQ!s3'`S1z!sS$z!sV%M>S1{Q11O1f2g00M\S1|Q11f2O2S1}O4f1Q!sF&O4g00N:S1~!s5$g00NXS20g00O<S21!s;'OgS22g00PFS23Q23g00PfS24g00QFS25Q!sQ&Q22Q!sG$Q!sB%jS26!ta%RUS27!s1%S8S28!s1&[S!|8&8O2S2:g00T>S2;!s9$7!x&%2S2<O3S2=Q!sQ&>!xE-2>O2S2?O3g00TaS2@Q!sc&3O2S2A!uU$UHS2BO7g00UhS2CQ23O1Q20!u&7Q!uA9Q!u<$Q2?Q2@Q2:O4Q2BO7Q!sr&g00VJS2D!s`7f4O6S2EO8O8g00Vn!sJ,4O2S2Fg00WPf0f2Q1hg00XBS2Gg00XbS2HO2Q1RQ!s6$YBf0f2O2Q2HO3dg00Yn!u\%f1O3O4S2Ii2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!zM$@i2A4__x!}/%Ai2B4__p!sB%B!zF+!#4&&6f0!wb/Jf!s,$K!w9$Q12f2f1O2f4!#7;112@!s+$A!s+$Bf0g00ZMS2LfD!#;<$3f7O5i2C7__arith!tv$Ci2D7__sat81!s7$Di2E!s7&2!s7$Ei2F3Hf0!s3$FO2i2G3Hok!u2$Gi2H2Ec!s2$Hi2I2HB!s2$Ii2J2Hn!s2$Ji2K3HRg!s3$Ki2L2HC!s2$L!s+$!#4R$!v%%!v=%3!s+$4!s+$5!s+$6!s+$7i2M2H!#8K$Mi2N3Hn!sc%N!s+$8Q10Q1a!vf$!#8d/ZjS2Mf3O1!#8hPp,3Hmcg00[IS2N!#3M$!#>`%Q1pQ19g00[dp,1tO1O2O2g00]=f;!#<<'3O6Q2Ng00^_S2OQ!#>t$8!#6N&!#=q'CO1S2P!#=@'2QO3Q!sU12>O1S2RO3!sj0lO1S2SO3O2O2S2TQ2N!s],7!#7L&!}y&UO3S2V!sC0BO1S2WO3O2Q2N!s@&:Q13O3S2X!t7+!s`%Y!yz%!uD%_9S2ZQ2XO1S2[Q2Z!sR&;f<O3S2\O1!s7&9Q2WO3!zb/Q2[Q2\!sE,!t&$]!sH/O2!s$%!uC09Q!v219Q!v&-9Q!uz'!sZ&2Y!u3,WO3S2^O2S2_!u[,;!u[&`Q!tJ'!s`$ZQ2`O1S2a!uI,<f=O3S2b!uI+:!uI6aQ2b!sE,U!sE1!uD&!#Cu&@Q1^f?Q1_f>fCf=f<!yD%O7O5f0!uW,;!ug2;!ug/;!ug3!s=+!vm$c!s6,!xK2>!un&d!uT'!sX&e!u{1dO1S2f!u{,?f@O3S2g!u{+=!u{6fQ2g!sE,!s}$h!u~6!wh&e!tP,!wh$iO2S2j!tx,?!tx&kQ!sl'!tk'kO1S2l!tk,@fAO3S2m!tk+>!sy&n!tn1lQ2m!sH,!tn$o!tn3!wl+DQ1^fCQ1_fBfGfAf@f?f>f=!wl,2oQ2n!vy/B!u#&p!te'!xw-!u1'pO1S2q!u1,CfDO3S2r!u1+A!vv6qQ2r!sE,!u-$s!u-4!tU+C!tU&tQ!sL'!tK'tO1S2u!tK,DfEO3S2v!tK+B!tK6uQ2v!sE,!{@4!vN+HQ1^fGQ1_fFfKfEfDfCfBfA!vN&!sg%E!ti$!tv+!v=4!s?%F!sL$O1S2w!s;,GfHO3S2x!tz+E!tz6wQ2x!sE,!tz5!t4/G!t4+y!s;,HfIO3S2z!t4+F!t46yQ2z!sE,!t42!v-+LQ1^fKQ1_fJfOfIfHfGfFfE!yV'!t@'I!tU&!s8,JfK!s7$!t`&!tO6!sP+!sb'!s5%KfL!v{+I!tg4fDQ1PfLfKfJfIfHO5!#3?/Mg00_RS2{!#8{$3Q!#;1&fM!#?S$MQ17Q1mO1S2|!}~-!sL'L!sL%LQ!sD%!sB0KO2Q1pfKfJ!|o%Rg00`0S2}!#<a$O2S2~g00`PS3!#A8%fJfIO4g00a0S31fMfLO2!#5D%!v}'QQ1^fPQ1_fOfTfNfM!uQ%!#6C2OQ!uI6OO2S3!t~$O!t~&S3!#5{%33!u10N!u1%NfM!u1&Q2~Q!tt+MfLO4Q31fPfO!to+!se/P!v4%P!v413!sz$OfN!sz7NfM!sz%QfP!sz%!ui+UQ1^fTQ1_fSfXfRfQfP!sl$!ui&!tC'RO2S34Q12fR!tF24Q1pfRfQ!tF7QfP!tF%TfS!tF&!u@/S!v#%SfR!sc7RfQ!sc%UfTO2O3!u%+YQ1^fXQ1_fWf\fVfUfT!sj$!u%2U!t+%!sd%!t+4UfT!t+%XfWO2O3g00bMQ16f_!#GE,35Q1oQ1rQ1uQ1vQ1]!#FD$!#F9$S36Q1t!#Ch&wQ1xO1Q!#O=%!#O2$Q1}!#Nj-S37Q!#Nh%!#L/X:Q2@!#M],!tr&8!#L?%S39Q!#M6_A!#M6/S3:!#M9,cmS3;!sz\=!sz+<!sVB=!sV$8Q11Q38Q2<O3S3!sd'O7O8O8Q2FQ2I!#M?$!#M3$!#M&$pB012@!s+$A!w['2f0f!vB$>!y&&!s3$?!y:+Q16f2!x^/@O2S3AQ12Q3@Q16f3!sC/BO2!#V@0!#M/-f0!#Lw$afTf`O4!#Ln&O;liafast_de!#O2$O!{k1Q!#`s,Q35O3S3C!zw$Q3C!#`E6!s%2E!#_s0!#Ia'3D!{[%2Q35!#Jw'2!t;016f`!uU/EO3S3F!~<$!#:z/!tw'3F!tf&FQ!t+-E!t+=a!t+/GO3!t%-!~&+^Q1^f]Q1_f\faf[fZfY!}H$!~&1!t$3b!t$/HO3S3I!tj&I!tj-16fc!sO/J!ty=d!sN/K!ty0g00dQf_fdf^f]f\f[fZQ!~X?!~CE!}^E!}1,Q!}+:3:Q39!{wMS3L!t}&3>Q!{g-f2O2S3M!#UO$3O2S3N!{I=S3O!{L'ffYfe!{L'!{=%fTO9Q1Sf_!{0%KO3!~/$Gp-0g00f1S3Pg00fOS3QQ16f]!w8/Rf\O2S3Sg00flS3Tf^f!#G^%Uf`Q16fe!sT/Uf_f0Q3Rf\f[O7Q!#>1&!t7%gIS3V!sf%!#Pb$hdS3W!#l7$fbg00j>S3Xfbf]f`faQ35O5S3YO3S3ZQ1Ug00kZS3[fbQ3YO2S3\Q16fg!tL/]f`f!#3R$f0O7O2i2P3mx'i2Q3mn'n200112:00012012P12Qn010!s#$2!#b#$R2nl!vR$Rg00m5S3^Q1JQ1Sf`!vY%UO3S3_!v\%Q1JQ3PQ!vR%^!tV/`f]O2Q3Tf_!vJ%S3aQ1_faQ16ff!sO/bf`f0Q3`f]f\!vM-!t$$V!sd%S3cQ1_Q3[fcQ3Xfcf^fafbQ3EO5S3dO2S3eQ16fh!s}/ffa!u~-!unES3g!uk%S3h!uf$!~`&cQ1^fbf0O5i2S1d!zn$SQ3^!tq$!#5r-!v5$i!s=$!sa0Q3gO5i2T1z!sb$Tg00mSS3j!{T$_!zC+Q3aQ1UfaQ!v/;!sJ$cQ2NQ!yF+cQ3dO3Q1UQ3eQ!uh2O2!ujE!t_%f0Q3ig00mo!#sV/1tf`Q3Ug00oGS3k!uI%af`fZO4O6S3lO6!u0'PQ3SQ3Tf^Q3i!{~,3Uf_Q3i!{p8Q3V!sT&!uG$Z!u:$\Q3]f`!vt1]O3!uIO!wZ2b!~D%!#^6>!#uz7Q16fp!yd,!#v//3m!#7c%q!z,/n!#7c%S3oQ1Q!#HW%7f<O3S3pQ1Uf:Q16ft!sY/q!#uv/3rfvQ16fu!sI/s!#7q,!#CH2|Q11!#>o$t!#7xC!#7V,<!#78B!t;$4!#?g+!#jJ-3u!#m`/@f0fwfvO2!#6g-!#p_&!wN/sO3S3v!#Fd$11f>Q3vO3S3weQ3wQ!#t#-vO2S3xQ1;Q2Mfx!#>i$y!#=a%xQ16Q1;f!ut$!ta'O2S3zQ!#t:2!u@$!#t5$gQ3x!sb$!td$3xO2Q3y!sK01Q2J!s2%S3{!t/&O1S3|O1Q!#soNj!u&&Q3|!s^'!sa'2M!sa&3{g010gfx!u?+!#tJ&x!uD$<O<O<ftO4Q3zg011KfyO1!wR';fyO1O2!#Ij-!#j^,1!y<8!#qp+!s+'!yN$4O2S3}f4!#It-~f2!s5,f!sP'3O2S40O4!#J9`7!s+$=Q38O3!#Gi+!#JJ%!#f'%2S41Q2<O3!#oh1!t@X3=!#p\7!|0<!#J[\!u:%CO2S42!t<+!#qe86O6S43!t\/!vSI=!vS%41!#K0&8!#B7Ji2U4__x!#mm$Ui2V4__x!#mu$V!s+$B!yX42Q2KQ3@!}'&@f!w_$4!#Bq+5O2S45f6!#F#%5Q3BQ16f4!#3,,46O2f5!#C03!#C61!s+$U!s+$V!#qn&Q12ftQ2|O2ftQ1;f}O1f{!#7;$4f9fQO8!#3q,!#RG%i2W4cstr!s4$W!s+$Fi2X6heq_!#@X%X!#h@+!#6q&!#7x&f0OA!#|1$!s+D12Q!s+$Pi2Y2k'!s2$Yi2Z2c!s2%Zi2[3pl!s3%[i2\2s!s2%\i2]2m!s2%]i2^2R!s2%^!#:8>3mQ!#9B$3pQ3r!#?;'=Q!$/Y%\Q1]g0120S47!s7%O2dO3Q1GeS48f<Q1_f;Q3s!$-a0!wY8!wk7Q!s+$P!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^g!#AI$PQ3QQ3Ef_!#C~$af!#7E$49O1g013:S4:Q1RQ2GQ49Q2H!#`E$!s4$g013ZS4;O3O2Q!sL+!sw&Gf`!sw%bf2!sw%<!sd0<Q4;!#Yt,gQ1^ff!#Eq/3Hfa!si%cf!#s:$4=Q1_feQ16fj!zv/>fdf3!sV$f`!#Eb4!sd$!#E_%gQ3XfgfbfeffQ3KO5O2Q16fl!st/?fef5!#EYM!#g[&2GQ4=!uZ%3^Q2GQ2H!uF$!uX&iQ1^fh!uX%f0Q1_fgQ4?fff5Q3Kfcfb!u05e!}l%@!u3&iQ3XfifdfgfhQ3bO5S4AO2S4!~#$n!u9/Cfgf7!u9Pi2_1b!{D$_S4DQ3j!x9-Jfb!wN%df4!wN%E!uU$Gp-0f0Q1U!u@>p-0Q4@!#F}/iQ4A!#F}$4BQ!ty2!#F}K_S4Ff5Q2Hf0O6Q1UffQ16fk!#D',ef4!u1$faO7g014:!uB$KfcO2S4GQ3T!v}'Hf!#eH&!x2%G!zf0H!s4$!#ns'2G!sm$UfdO2S4I!sQ/3Tfff6O2S4J!s=&!xh&kQ1^fjQ1_fiQ4Cfhf7Q3bfefd!#n/+!s}&]ffO2S4K!s}2if9O!$'m$!y5&!tZ-!$6b$S4L!sF&p!$&J$!~q%S4MQ1p!sI%!sX,!sG$S4N!sX$S4O!#Y3%4OQ1pf3f!#\}'g014]!sc%f1!w^$!wL%1!wM$!wP'!$$x$8!th&4MpB1!s;$1128f0Q4>fif2!th$!s2$O2!u:4T!u:'P!un+11!tt$3S4Q!u@'R!s>&1f0O3S4S!sd,!uF&T!uF&U!uF'U!sX&3f2O3S4V!uL+5=!uLSR!uL1fmf=f!#r}+mf=O3S4Wg015]p,2fx!$C</3mem!$CB8ra!#L10p,2HHfr!yM%qfpfufofnfmflfkfjfi!#Jv%3LQ!#Y'+wfjfv!#Y'1KfG!#KI<!#K?Cg0173S4X!#B:U:g017WS4Y!$61%2QO2S4Z!#B?&!szYQ!su,RO2S4[!#C6'!s^LSO2S4\!#fp+7S4]!#CUI:Q2@Q!u9+S4^!#CIBS4!#Uu$!#r6&0!$%S10!$%S-0!$%S+12f!vO%!#BR-S4`f0fnfb!#Nl1!xL$!#D3-g018>S4aQ1xg018^S4bg019JS4c!sD%:3S4d!s1&\!to${!#8~'eg01;=S4f!s>$M!$D,%S4gO3Q!s;%1bO2S4hO3S4ig01;fS4jO2S4kQ!tA$Q4bQ!t7$Q!t2$Q4eQ!ss+!sv'1S4lO2S4mO3S4nQ4hO3Q!sk%o!sk'!stF4lO1S4pO2S4qO3!sl/r!sc'!su5k!sAF!s/+r!s8=!t$Gr!swF!uU>pO1S4sO2S4tO3S4u!uX/v!tD=!t_[!~{&O3S4wO3O3O3S4x!s/%!s$US4y!#Qy>!$Dl%3Q40O4f3!#Ql0!sO/}!sC/S4z!s5/O4S4{!#Y0C!#O~b=!$8}$4|O2S4}!~Z+~!#P1:5O6S50O7S51!#R^C!#6r:<RS52!u-U4}Q4YQ2A!ts'53O6S54!#T5_!sz&!#xb&2>!~m$55!t2+6!#6;K!#7&+UO2S57!si+8O8O8S59!vNYQ!uXE!vk:56O!u4WWO2S5!#zd'5;!u4%<!u4[3!s_+5!so$=!soC!#<%958Q5;O7S5>!#r:E!#=RD=6S5?Q!$MB+YO1S5@O!#Xp&S5AO7O8S5B!#Wr$O8S5C!#WwF!s+$U!s+$BS5D!#Wd/2NQ3?f3O2S5E!#D&&!$7~$5FQ2L!#D-%5G!#CT'4!#<+'3!$8q$5H!#Rf-S5I!sE+13O3!sj-J!s?&4f5O3S5K!sA+!s>'!$<;$5L!sv1M!sE+!te%N!sU,!tM$!#Gh%S5PQ2OQ5OQ5LO2S5QQ2NQ45Q1pf5Q!vd$!#YQ8!#Tp0!#Y]4BS5R!#YZ$p!#YZ$qfpfmfMfUfVfZf^O9!#D'/2f0OPg01=]S5SQ1HQ1HQ2Ng01>7S5Tg01?@S5Ug01@MS5Vp,2fxfsQ48frg01ATS5WO5Q!s?'0Q2GQ1GQ3TQ16fv!#Ps,5XQ19O2Q!$`Y2!$`A-!s22=Q1ZO1S5Y!$#7'5Z!$#J35[Q1]Q!#Xk$5[!#Xk+5\Q48!#Op,101frQ5WO5!#N|%!#m%60Q5XfpfoQ4CfmflO;Q1AQ1@O1S5]!#J_$g01Bef0g01D2O2Q4;O3S5^!xO$Gg01EGS5_!#K$%5`Q5_fu!s2%a!$9i&i2`1r!wn$`O2O2i2a1R!{O$aO2Q!wG-Q5TQ5U!vw+tQ1^fsQ!w3>w!w3/b!w3/!vA$O3S5cQ1^!#R{0!sy&!v1AbfqfpQ16fo!t1/dfnfmO;Q5]Q!uw'Q!ui%vf1O2!$<Q,!ua&!u\%!#RE'!uH&1_fr!t1%@Q!sz&!#RE%!u|6vQ1^fu!u|?y!tq/e!u|%!un7u!unFefsfrQ3nfpfo!u_8x!xJ%f!ub5!u15wQ1^fv!u111!u10z!u1/g!u1=v!u1C1Q5gftfsQ16fr!s{/hfqfp!u@3_f!$3X$5iQ5_fy!x&7!wz+xQ1^fwQ1_!#tt${!t'/jfufDQ16fs!s</kfrfq!x@&!v/1yQ1^fx!v/13!v/0|!so/l!v/=x!v/C4Q16f}!st/mfwfvQ3sftfs!v/56!v/%nQ5_f|!v/8!t8;5Q16f~!t8/o!xj$5Xfuft!t857!t8%pQ5_f}!t85!w?+|Q1^f{Q1_fzQ16p+01@!t3/qfyfHQ5bfvfu!|M'!tm77!sc&A!sc/rfzfyQ16fx!s</sfwfv!u#5:!u#%tQ5_!so$!u&5g01FNS5u!u/$!tx&^f~f9!xJ/p+01C!t=/v!xM=~Q1_f}Q5vf|fKQ5gfyfxO7f5f0Q3jQ11f{Q1!$&m+:!t53D!t5/w!t5<!tx&_f~Q5wf}f0Q5jfzfy!#jm$012Rg01GoS5x!t6%9f~!tc'{!tc&Q1t!$6Sl!#XJW=Q4YQ!$?Q'!$@4F!$BW'O7!$7'I5y!uU&3>!#WK'Q3uQ3@O3Q12Q3u!#l0$!#@24S5z!#\t%p+01EfwO3!#?p/wf1Q12Q5v!sJ$O2fKf:!w]$f~f}f|!wW&fxf2f0g01IMS5{!#Xv+}!$L>6}!#Xw$}Q!$NY7|O2S5|Q12f|!sG$S5}O2S5~!sK/Q5jO2S60Q1p!tO$O2S61O2S6!$H[3zfy!$H[$}f|O2O3S63O2S64O2!#Yu'!#w,3!s%$!#U<2!#XX,4sO1S65O1S66O2S67!#U`865O2S68O3Q4tO3!#UW&69!t%&!s/+!t2,qQ4n!sN+:!sE4uQ4m!sE+;!sm':!#W7;67O3Q!#[F$!sY$<!sY'<!sb3!sA6!s/+!t74!s86!t$>!se><!seF!t$[!#Xb'!s$a!#XYE6!$'4%!x\$=O4f2!sG:6O2O4S6>!#Xz33}f6!#Y?,6Q40O4!$'}b!$'l-lO2Q2<!$$X$!$O;+6?!#V^n1lO!}8$@O4S6A!t0&B!$+'|6@!$'xA8O6S6C!$,V[!#[n<9O6S6D!t#E!#jGc!#fZ&!u_'!#Uk[Q!${E'2|O2S6E!xq+FO7S6GO7S6H!#Zb{!y\G!#Z3'6I!#ZvH55Q4YQ!#\y+6J!$0f$!#\v~!#\v46I!#\vJ!t~&!u^,K!t~_!#\h+6J!slE!zG:6JQ6KO7S6L!st,H!#[Z&!s$,!#[aQVi2b4__x!#B~$bi2c4__x!#w1$!$|`$Bi2d4__p!#Q2$d!#<p<4!#[0'6!#>}-7O2f8O2S6M!s:,6O2S6Nf:O2S6O!#?e+4!#?e64O2S6PQ12f4!{v&!$b@'!$zE$3O3S6R!#\F29!tT%c!#[3-!sA'!#]:0!s<&:f7!s;/2i!s`02XQ!$ts+j!$xv/!u%59!#Ah$9!#Ah'!sq/!s+P!$7i<b!s+$!%:X$B!s+$d!#]G$~!vD&SQ1pfNQ3DO2fNf{f~p+01F!#Di'@f2f@fRf[f_fcfdfhflOA!#uF/5{Q5~Q64!s/$|Q5}!#uX0!#{%R!#5f>!#7`83O6S6T!#7`,3:!{FHBS6U!tt&2NQ14f1O2Q3?!vs4BS6Vf0Q6Sf~f[!#Gn0!uay6TQ6F!uF-6F!uFKW!uF+f!$cT$!xS&X!#zc'!s5$Y!uZ7Z!y-$Q13f~O2!ua5O!xO$62Q63!s/$0Q61!#H;6!$Fn8!#Ak%!#sT3!$F_-2!#sQ/6[!y?^EO7S6\!#8MC!#rp+3<!#5kOB!#5;5!yZ%2O2S6]Q2NQ3M!#4B$^Q3A!}e@!}M,!}C%}f|!wG$}fWf[O6!z-=!w7?!w=0!#F:&40!#we/6_!%=r0!#Eq`=Q5?!#E^-`!#C%Y!#DTE!#Eu%Y!#A{+50!|>/`!#;$U!$HF1pQ!%:I$!#7T+3O2S6a!xB%bQ1pQ3@f3!$d'<!#70,B!#3D&|f}fB!xB3O4fTO4!#J9$P!#T',O5ef>!$]n$f!$ec$U!#Y/%6p+01E!#Yb,6cf~f0Q5lf{fzO7!uF$3fGf|f>O6O>i2e3Hle!s=$eO?fKf=O6O;i2f3Hfr!s=$fi2g4HRg!$G,$g!$6C$!$6A'1012!s/$00i2h1H!sK$hi2i3Hms!s3$i!sX'11!sX3!sS%!s+$a!s~+!sL-!$>P$i2j1e!v/$ji2k2C!$/z$k!s+$hi2l2C!%=h$!$J]$!su%!%=M$l!t{?m2C!w,%mi2n4Hok'!s4$nQ4Ef0O!#@N$mf0O1Q!$Cm'4;!$Cm'4;Q!$Ah'4EQ4Ff5Q4;f0O6!$^y2df4!$^x%!$AB&hQ3XfhfcfffgQ3UO5S6!$aQ&[fhQ6d!$Ev$m!x5/efff6!$AhAQ2G!s%$!$<R'P!$>C%!u-$!#?W$2Gf!#p>%6f!s6&1!s6&g!$?#'6hQ2OQ6g!sG&0Q!$Ie%!s}+2!{f$!s]%!#@t%Q6i!t1,3!tA%6f!$?<,Ih!$<n>i2o2b!#DO$oi2p2b!%A`$p!uJ&6h!|=$o!s+$pf0Q4IQ4Jf2!uN-!s9$;!$CJ+J!u+'!sG+3QQ3bfe!v/'!$?1'gf7!vC/2ffQ3]O2!%-F+hf8O3O1O2!$Ij+K!sj&!#8-'!s=%L!s=&2f1!$B1+S6jQ3>!sI'N!vV&k!vV'kQ3N!vD+JJ!$@4C!%SU%!tJ&6j!v2$;!s+$:f0Q16fi!yP/lfhf1!tb%hQ6l!#^F;!%#\<!$\Ad:Q2@!#d@+S6m!#8O|!$Yo'S6n!#8J0!#M+:mQ43!$uUL!s+$!#8f&B!#L>72f0Q3uO2Q6b!yg&2Q3BO2f6!#8bH!#>3'2ZQ4WO!sx$m!#B~%o!$DF%2fJO7!#8z-!#5Y3l!#4j,3T!{&$2!zs9P!{b&ZQ4QO1S6p!zu'q!s:$S!#5Y+T!zz&r!sH'sQ6r!sK$V!%cc&g01Jj!$IR%6t!{,Mq!{,1fjf:!$Na$!};'jf:O3O!#E//!#PU2!#aC$!#fA466O1S6uO2S6v!#f3,hO3S6w!#d\'x!#b'&!s/~!s/~!s/}!#e1~1}f4!#Ei14Q3}O4O4!s?,!sE240!#Es0!#4LD!$<QW1!#cu,BO2S6y!#q[&6S6z!#4p|!t6+Q!$hN0!#P7Pn!#Rr:!u5${!t#E!viu!$@<'6|O6S6}!tPD!szE!#g;'S6~!su,!w&@!$Cr&!$@n%70!#b6071!#`6]!uJE!#b6:~!#b6J!t~&!#b6'72!t~_|!s_+71!#b6[71Q72!#<WECQ6z!$ow&!#bKZ!#<g-i2q4__p!$p?$q!#8a8!#92$0!#9A$!#`$'NQ3Mf5!#He%Mf7O2Q!$>e,7O3S73Q2V!#=C-Q5N!$?:+7!#c0&5f8!t#0^!sY0!sJ&!#b?$75Q!%\P+_Q2Of=!sG&7!sk0!#`zQ!#`n<!#?-%!s+$q!#`h$kQ4?O2Q6oQ1pf=!#`h$nfjf=fmf2fAfJfRfSfWf[O>!#?BD!#=p,21100!#Nx$!#Mi$!sR%!#A4%cQ3K!#Gu-ef5!#Gu$g01KK!$^ydj!$+:$ifhfmfgfffefdfcfbfa!$^y6ofbfn!$^y1Cf?!sQ&4_Q4`f0fffZ!$Ys6Q5DQ!$Bv&h!$Bv$ifhfefEfMfNfRfV!$Bv10OO!$>N=kQ48fj!$;P2!%{n;!$B/$!%{=476!$At+76!$At+77!t'&O3!$D;$LaS78!$;m6fnfhfg!%+7/4CO3!vj%O<!$;|5m!$>]>!$A;?lQ1^fk!uk9!u@$O3S79!sH&!#j3$!u':ofifh!u'05dO3!xq%!u'8n!$@bG!to&!$qN1!#Gg$!$qK$lQ3XflfgfjfkQ6lO5O2Q3nfjf:!$q6?!$AH;nQ1^fm!v1379!s:&!u{@qfkfj!%190nO3!zU$g!u{8p!u{9!td5oQ1^fn!$@{279!s:&!td>1frflfk!wa1hO3fjfifh!td3iQ5_fq!$@A?pQ1^fo!wY3lf<!wY+pQ3XfpfkfnfoQ6e!wY%sfnf>!wYE!um1qQ1^fp!$@a279!s:&!um>4!$l%$Q3v!#Nd$!u_3nQ5_ft!$?q:!sy85fvfpfo!vh1XO3!$m7$!t/3pQ!$Ki+!t%%!$Hw2!v`2pf@!v`+tQ3XftfofrfsQ3n!v`$5efrfB!v`E!u287fxfrfq!u21sO3fpfofn!u23tQ!$HQ2Q!$?e%!$HD%f9Q79fv!u93sfCO2S7:!u<&wQ3XfwfrfufvQ3qO5S7;O2S7<Q5lfufE!uB@!$?u$^Q2~Q31!t$'=Q2~!$@#,79fw!tR/f0!tH&xQ3XfxfsfvfwQ3sO5S7>O2S7?Q5mfvfF!vdBi2r1ppB012rQ3jQ2~Q7:Q2~!#b,-!%Q=$!#a~'xQ7>O3S7@Q1UQ!t55!#a[8!t0%f>Q7=g01N6!u\'A!#c@17=!t:0wQ7;O3S7B!t:$!vk4!#bo93TfDQ13O2!#by&!t/-2GQ2~f0!$<h'Q2QQ2UO4S7C!sB%Q3TfFfvO2S7D!sL-R!sL&E!s:-SQ2WO4S7F!$D<0!s41!uF0zQ3XfzfufxfyQ5bO5S7GO3S7H!#e]%zQ7GO2S7IQ5qfxfH!u`D!t#'yQ3XfyftfwfxQ5XO5S7JO3S7K!{:$n!x1%!ve5!ut&7O2g01O_S7LQ!xF5!sK'f0O!#Fs$n!vp5Q3TfEfuO2Q7EQ!v/3!tJ$K!uY&yQ7JO2S7MQ5ofwfG!uYC7D!x4>!t;6S7N!w90|Q3Xf|fwfzf{Q5eO5S7O!#im'|Q7OO2S7P!#o&%B!#cI,7QfzfJ!wHL{Q3Xf{fvfyfzQ5!}>$RO3!wE0!uy$!uo/!ym&7O2Q7LQ!xt%!xj/!sF'!w@/!sn9!zI$!sn>!sF%!sn,n0112_01!$]s%1O!#o3$_!sDA!ud,vQ3XfvfqftfuQ5kO5!#na%!$FQ+g01P:S7S!s1%QRS7Tp,2dsO1fuO3Q!s?'S6S7U!s?-O4S7VQ2~!#CP+5SQ1IQ1I!#>h4>Q79f{!#>h1g01TZS7WfHO1f0!#<&%S7XQ2NQ!&EyH0!}@%2GQ1yQ2~O1S7YQ3QQ5bfuO2S7Zg01UmS7[Q2~f2g01VLS7\Q5bO1S7]O3Q2GQ7Yg01VlS7^Q3TfxQ13O2O1S7_g01WJS7`Q2~!sN%Q!sI&fy!sH%aQ4a!t#$Q1w!tL&bO3Q7b!|b2!sL$g01WgS7cfzg01Y>S7dO2!s@%!#4U+15!uA$1Q7aQ15Q5!%aq,Q5!s|32UO2Q1kO4Q7bO3S7eO3!uG-Z\S7fQ5bQ5@O2S7g!t9&!tN&[9S7h!tN85b!t#%2U!t#+iO3!sd1\YS7jO2S7k!sg91!&0B$?O1S7lO1S7mO2Q2S!sw+nO3S7o!#70;101!sB01O2O9!#Ke$^;S7p!#D}6!$35$xfHO8!#Di5@!#B06S7q!#IQ']!#K^+!#<O0cfw!y`%r!u^$!#<G+!y#%3QQ3sfsO2S7sQ!y|%0Q7\Q3sO1S7t!wV'!yO&v!yr+uQ!ym5vfw!sC%v!ym&0Q!ye>Q7cfxQ7dO2S7w!y^=vQ15Q3!$`9,Q3s!y^Bx!y^,Q7fQ3s!yY$!tD0!yQ93s!yQ2!yN/xQ7j!s\;!y61O3!#8t2y!y3@!#5}$rf0Q7Vg01_PS7z!#3/,fwfuQ!%]H&xfwfqO4O5S7{O6!#@K-!x>,qfrO2!x;%Q7V!x<$q!$<&$!ws-u!x9&!x66ufv!x6%|!ut'V!x7CwQ!~lA|!vG$!%\Q,Q3q!x4@!x12q!x12w!x1<q!x1>w!x1<q!x1B!x-A!#:+1!#9f$Q!#9z'Q7d!#9{&Q!#9v'!s;$O4S7}Q!#9wH?Q79f|!#Qa3WfI!#9r,!#9oQ{!yL,5s!#E^$~!yO&!uC;fy!uB5fy!uA$80Q7\Q5sO1O3S81!yj0y!z,$S82O1S83!z36yfz!z3$84!wf&8!#3D9S85!#3e%!z-=84Q15Q5!#3<-5!#3<A86!z115!#3<$S87!yV,{!z4;5!#3?2S88!z7/{!z7;5!#3B2S89!z:P!#9O$Q!#9J<AfyfI!#9J7A!#Xs8!#9GBwQ!#9>-y!yX-XftO2S8:!yXCw!yX6w!yX%;!yX$X!yX%<!y70w!#9r&8=!yU6wfx!sC%>!yU';!yU;?!yU&0!yU=>!wb$X!yU/X!yUB@!yU2X!yU&A!xt,y!yU$S8B!xw7X!yX4C!yX/y!yX<X!#4i3S8D!#4lN!#9t+}Q!#9o0xQ7d!#9p'yfxfrO4O5S8E!#9p-!#?0&!#>~&!xf=v!xf6v!xf%FQ!#?R-!#?C1!#?5%Q8F!#9}@}Q!#>9%!#<^B!#7VCh!#7V6h!ty%GQ!#7VH@Q79f}!#7V5J!#JJ-8H!#7YQ|!}#-efwO2S8I!w?Cz!w?6z!uD%J!}#$e!#>]3z!#7V%K!#>`7zf{!||%L!wa'J!waC!|z<L!{+$!&#Y,Q5e!|z@!|w2e!#>Y,!#8a75e!#>Q=|!|f<e!#>Q^!#7=CBfzfJ!#7=7Bf1O2S8M!#Id38N!#7CC8BQ!#7C-z!vE'Z!y8Cx!y86x!y8%OQ7]O3S8P!ss'_!y#1!#PR%Q8O!}TDe!#4L$Q!sa'!#O:%f0Q7iO3Q!#MhO!#4e+8G!#4e1yQ7h!#4e'zfyfs!#4e$R!#4e-!#:W&8:Q!#9_'!#9P'!#8r&Q7}Q!#8$/!#7u'8GQ8CO3Q!#6iP!#4#Cj!#4#6j!wO%SQ!#4#HAQ79f~Q5WO5S8T!#4&0K!#DZ\}!#4#,gfx!#K$'!yj<{!yj6{!uA%UQ7\Q5g!#3|3{!#K[<{f|!#3y$V!wH'U!#3y[V!~?$!&3-,Q5g!#3yNg!#KT-8G!#3D6g!#3z9!#4P8g!#3r~1Cf{fK!#3r7C!#3r$W!#D4TkQ!#3o-!#Jf&7~Q!#In'!#I\'!#H~&!|[$!#H4-!#H%'8GQ!#GV+f0Q!#G&Q!~i-S!~i2zQ7j!~i+{fzft!~i%X!~i/!#5},!#5<-!#4V3Q8GQ!#\:,8SQ7n!tw21!twAg01`h!#N%%g01aJS8YQ1p!s8&Q12fvQ5sO2Q7~O3Q8IQ2GQ!sH&!}%%12fxQ5gO2!u4+!$W|$!tw$f1!}IC}!}I6}!}I%Z!}I$l!#HH$[!}10}!}L=}f~!}L%\!v3'Z!}L@!#5P;17Q1DO1S8]!#5X58]!tr%^!~1=\!|V$!%t^,Q5l!~1Ol!~1/!tt?2PO1S8_!tt7_!tt%`!~@7l!#?j:!v0@>Q4|O1O1S8a!t?7a!t?%b!t?9!#3Y=1!zg3S8c!#:J3!#9aEFQ79!%9q$!#9d$d!#9d0P!#9d[!%;}$!{<%4!{<Bp+01A!v=5!s=&O4S8e!{B$!#^B3!sH$!{B<!sD$p+01B!{H%f!{H'e!{H@!zc?f!w`$!#^D-5!#^DN5!#^D/!y~9!#^=;!y<9q!y<P!#9oRH!#W#$P!#9r7H!#V}Ji2s4Hok1!sJ$sf1!%:?%y!#5[38[O3g01an!zA$!$;v_D!zI$!xl$!xv+Fp!%=9%Nf}f|f{fzf<!$<+5!uo$fzp+01G!$<21[fR!$rSE!$qrD!$qSP:!$qSVS8g!ts06]Q6^Q3M!$B9?!$B,%S8hf0Q12!|n%2|O2S8iQ1p!v^&O2!vq+@fYf]!$l?0f1!%wH]Q!%`},5AO!&CaE!%t+-UO3S8j!s6,!&v5$1pf1!}-$!uk/f0f}fnO!%t&?!$Us$!%n@/w!#Lo$k!xZN!%6I=EO7S8l!$KXC!%ww+!$xB<4^!$K<$S8m!y@N!$wd-3?!'/Z$!vn'1!%x+11!%x+-1!&zY/!&Wx%Q2QO!&`A=!yx%f0Q8i!#3]$~f]frO5!yS00O!%\R$si2t2Km!s2$t!$`t$2fyQ5j!#3;4cO3g01cES8nf~Q13O2g01cgS8o!t{&!s;$3Q3T!sE&O2!#8l%@!$1n'!sR'p!#9H&3!t40E!#9N'f1!#9a:Cp+01D!#9a$p!#>ZA!sV$!#;88CO3!#7q%!#:?VpQ15Q7Q!#:?,7Q!#:?CS8q!#:B+7Q!#:BC7Q!#:BO7Q!#:BAS8r!s71!#@JHK!#@J%I!#`15U!#`1/s!#@JTH!x`,4!x`;Fp+01G!x`%t!x`FF!x`9F!x`=S8u!xcFtQ15Q6!&eR,Q6c!xcFv!xc,6c!xcD6c!xcP6c!xcDw!xc2!#?tCM!vL$fU!#?t7M!#Rh$x!#_\4y!#Rk8!#?r&!~U'!'+$%8z!~X:Q2HO1Q8qQ!zl5fm!~u$!#3H,2U!#[r$11Q13Q11!{6GM!{6&K!{66W!{60{!{6UJ!x[,!$9s$G!$9s,8|!xmD8|!xmP8|!xmB!x\EOf2fW!xY8O!#EO4S8}!#XC=3!%_e$!x>%11!$I@8K!yy+Gf0!&no1!sA$!vO/~O3!st$p+01Dp+01CO<!t9%!$Jh$2O6!t49Jp+01!yp$F!&pw4!sB$!t5-90!t5%!t0%p+01BO<g01dJ!#GGdK!#GG'Ip!#I`&!ut&U!uQ2!tG$f0!#GQ9Op!#H3&N!#GT0S91fY!%6q6!s%$!#B2%!$tv'tQ4i!$tU&92!sE&!s/P!%[y/!sr,3!sN'!s/4!%[c5vO3!s:&68Q4h!{M%!sm$4!sd'!s/~!$t4T!%Z%E5Q3}O4f5!s=46=O4!&3i65!%?;,5!%;A+!s=-!$t=F6J!#LQC3!$p'_55!'$z/!$lFY!$pVE7lO2S9!t<2!$oJ:BO6!tZDg01e_!s?5!#IS5g01fCS96!tu896!%>z/9!&43&!sS;!%\o%O7g01fc!sI7O5!$qX-!#L=R!$voF!wLW95Q4YQ!&GR`!sj&!&GGH!sS&!&G</9!&ckJ!&3$$kO2!&f-/!$roeb!#Nr2!s%+5HQ5FQ12f5!&cn$!$nP$5Q3BO2Q7!$q+-Q!%:<&Q3QQ46f6!&We$5f8O!&+R&Q6OQ2TQ12Q1kf7O!$q_jb!#Od'!#VU$H!#VU$98fW!#9d'F!#:#'Gf3f5f:fQfSfdfyO=!#P2/8!%7D8!#8T5!s/%g!#7p0!%my&!s//!#6w/S9:!%N?A4zf3Q6_O4O4S9;!#WzC3!|cZ50!%9&C!~W/!%fU^43O7S9!&=LC!{mL=!&P'/!{]%S9=!%96k!#W+%1!wu$>Q2Nf4!&Zo$!#W;'6a!{E$!#Wf'5!#Wv15!#Wv-5!&P|-Q46!&P}0!s++S9?!{R@!%:5+98!%Lf$!{4$!#^o$!{E/5f`!{?$9S9@!{B/!#\qBv!zh/!#\sM58!#<|d!#]@,!&@u&!#\YV8jQ5F!%>5%5H!wF&3!'WJ,6PQ1pf4!&>WD!#\H498!w&+Ef3f5fdfu!%>A0!w#3!#`YO!vB-8m!utY!zj$Q3Mf3!zZ/2!zZ22!zZ/2!#_R/6aQ12f3!#_R5S9A!v9IF!v7$yO6S9B!#6W/ff2ORi2u2H!&t9$u!vg%2O6i2v3Mn!%]h$v!#R'8!#Y\`!#Sd%vQ!#Um7!#Tr8!%TA$si2w2C!'3S$wf0O1Q2ZQ8zO1!#Tv:4;!#Tv:!#i/H!#78A4Y!&{0+!&~</!#i@B!x\%0Q15Q2J!#Ol+!$fU%@f0!u>$!$dL%!{5'!#Vr'CQ15Q5!&E^,O!#RT,DQ!#W%:!#VJX!#^M7!yr$IO2O1S9CQ!#^MDH!#^M8H!#d/^9Cf2Q8|!#^<C!#V}E!tZ$fWO8Q!#VZ?T!#[,&5Q5!&Eo-9!w:$!zA/H!$/u&!#`bGf0!#`TF!$/a%T!u&%Df0!$/=,p+01G!wq9!#BM$!wq%E!wqFE!wq9E!wq`!#V`$Q5w!u\Fg01gG!#XC~!v/$!#XH9CQ9!#u&`!%D=U!#3O%A!%Gu+9F!#=7B6G!sH+!%H$W<!#Ky/S9GQ6F!%UKFQ!#4k-3O!&VV,9HQ2NQ3?Q6YO2S9IQ!%g5%!|4%f!&lK%2!%wh%!#=u4!#5J$Hf5fdO!&<00!#\G%Q8gQ8h!#BN%p!x8,!#BP$!#BK%`fd!#zA1!#J`9!#In,!#ILE!&%V+!#FVl9>!v[-JQ!#EEHQ!#Dr@!#zh8!s/D!&j<=!&l8F!&kY@!&jhC!wO+!&iJD!wO-5C!%nwa9JQ6^Q5JQ5KQ!&]T&!s+%Q!%FN,6O!&$f35!&^_$9K!sZ15!sE,UO3S9!%G''OQ9LQ9K!#CZ%NQ1pf6!&^IJ!y#>!#Co'!#56+Ef5fdflfmfqfuO:!y@?!#G3P4!#G3dJQ!#F2<Q!#Es30OT!s2$sQ9D!%n=$212h!#Edw!#DR$!#EdV!s+$wf0O1n10212_12`01021112j11128f2!%%6+212`!s^-t!%JR&212_000!s_%0!%JU%f2O1i2x2b!%J_$x!sk-sQ7kQ8X!v2&sQ8BQ8R!s4+7wQ8E!s4,rQ7{O6!#tAF=Q79fz!#t>5G!#t>'S9M!$=rP7M!#BY>f~fwfG!#rU7?f1O2S9N!$9%4S9O!wV6!uWJ7!uW'!u?$!sp7!so9!%'kP7IO9Q!$}E6!'@W,!w2$!%=P/1!v'$!%?c&{Q7RO2Q5rfyfI!%GkG!{x0!$bGO7PO9Q!$\_0!ve6!$V\,2!$V\c3Xf}fxf{f|Q5gO5!#Hq?2p!$R5:_f!&3P$!$R2>!w:+!$Xx%!w:2{!'zL$_!~u&@Q3X!s-$fzf}f~Q5lO5O2S9PQ6cf}fM!wPF!z86C!#~+%A!|l14Q7WfM!veZ9P!vQ>4!#8[$}fM!vQ3nQ5_fE!$Bl:!u15D!u1&B!u115Q7WfNO1f1!u1T1!w1&A!w1&A!&;P&@Q5m!xyB5p+01Ff~fN!uN3pQ5_fF!%O09!xq'E!uC&C!xt2!x`%O!xw/D!tl&D!tj%B!s]%5r!x}%Q!#}W%I!#Ok-R!sO$fQ!%MvJ!$MW,7!$MW&3!vmT4Q9Q!vP>!#>_+BfQ!vS3tQ5_fI!%R]<!tPI5!vQ&E!vQ&E!vm$p!$;,'Q7Q!xEB!w[$J!sX$fR!~C5;!~C$5_f!+FP$9S!t|3!xO+I!xO&G!xO6D!+$b$!xO'H!t|&H!tw+!$7I$Q6cO5O2Q8!&B|$fU!~QF!vEH7!tG&G!tG&Gp!yn'!#TP$Q5w!vEB<p!$5/=_f>!#5b$!$5+3!sv<=p+01N!tZ$fV!sv29NQ5_fN!w7%T!sy1!w5+!$44+!w55HfW!w5/L!ul&L!uq+!x^$KQ9R!'PN%p+01!$?s,S9U!sL$fY!%StE!uT7?p+01Pp+01IfX!uT28MQ5_fQ!uT%V!uT2!%Sl&P!uT&NfAQ7WfZO1f=!u_6KfZ!u_/O!u_&O!uZ+!wx$NQ90!u_-T!u_,!sI$f\!%T6@9!#F7'M!t-&!s|$!z{$Kp!$2i$!t#$!#b'-!t=$JQ8nf[!$F;$!$Fd'[!$Fd'!s@%S9W!#xl$\!$Fd3f]!#U>%!%LS31Q!%QP-_p+01P!%M}8S9!%&/3N!#]Q/T!uK&T!vX+Rp+01SQ9UO5O3Q1Uf6!uW&Y!y9/Y!sQ$fa!%Lz,S9Z!%L}7!zr'GQ2GQ1Gf2!%g}6!+d^,!'&s59!'#X%9\!''v<!+eE3!''n+!sv5]!sv&!&rz2!#:>0!w4%2!w40`p+01Q!w49!w121_!&uw'Z!vZ/!ww$Sfb!|mB!{{$n!$A3&f^!#w,%`!x13R!x1&!x#$!z[$!}2$!#;p&O!zV0!x@$4!sA&W!{r1Pf_!%UV/!t73S!t7&Sp!#4l&Q!tN%!st%P!t755!sA&X!t71Qf`!t7-!y7+HQ9\fDQ1_f6Q!yw/!t`+5f0!t_0U!t_&U!uk+!ti$!&wP&R!t_58!sA&[!t_1Tfc!t_/!$DA-!tk'LQ9\fHQ1_f:!sj&!+'3-9ap+01Vf0!t}0pB012R!&yL%dQ11!#6-8!uB$]!sg&O8!s\%f;Q13f5O6!sZ9Kp+01\!u{%13O8!t3&e!u%$Uf;!tr&^!u^1W!to0!t7&1Q13f6!'\u$:Q!u@&!ut$!sP+g01h\!#g?dMfI!tc$!tY%1!$@99!|p$!x7$_!$`g1sOD!#P4+!#GW3N!~z&9!'7$,9!'7$+fJ!#Go0!'1^/!t<$!x>/!'4_$S9cQ!'7_6J!#D[-!'1d89bp!{_%!vf-!'1j6P!#D38!#Rt4!uf4OQ9\fK!uKB!+:'-9d!'%K<K!uHFdp!#8T$!uH?!#=j2!uB,!|X+!u-&1_f=!sz8!'6m<QQ9\fM!uhB!+:e-9!'6p=M!uhFep!#32$!x2BS!#I?<!u71RQ9\fN!#[02!u72!+<M-9f!u7=N!u7C1Q9fp+01\!u7?iQ5_fT!u77!ww+SQ9\fOQ1_fA!tq&!+=p-9gp!#5c$!x14!ur1TQ9\fP!ur13!ur3!+:1-9h!ur<S9i!sq&!uu>!#;+&!+7^-9j!~H&!v/=nQ5_fW!v/82!'6d=p+01!+:q-9k!}5&!t8=pQ5_fX!t85!w?+WQ9\fSQ1_fE!t0&h!#7v0a!|G7!'6g>i!sf1b!tm?tQ5_f[!tm6!#Hu&ZQ9\fV!'6G4!'o,,S9!';n=VQ1_fHQ9l!yi&!uA/f!yW$!'52'V!sN9!'58+5yQ!'2+/m!wD$O!#t}0!&gW$Q9l!sM$O2fsf:fW!#:3$e!s~/fOf2f0Q!'2,,!sI%!&oF4!s>$O2!$Af%e!&oL'S9mQ!+KW/3O2S9n!s4&!$B4$oO2S9p!sM&9n!+|M$!'hB$9qO2S9rQ1RQ2~Q7CQ7CO3S9sO2S9t!&RW&Q1!#{nV!#z^,6H!#mhBS9uQ!$n7$14Q6XO2S9v!$n'/!v/+9IO!$qq/S9w!#yN$!~}$DO!$qz05{Q9pQ9t!s/$nQ9oQ1]!uH$!&Tj2!$CY$!$25I!&df$A!$2&AQ9n!+ur%Ci2y7!+PY%!s7$yS9x!tXm!'$;'!tX=o!tX'!tM%!&n>$9rQ9s!v8'qQ9xQ1hg01j2g01j!wJ$yO4Q1h!y1%O2!$UA%2NQ!z3%!yj%!yT/!#L+&!zH'!s:2!{''!#LAC!$;#$O2eQ!#H=$!|C0O5eg01k>S9zQ11ftQ13fEO4f>O>!yc$eO?O;i2z4Hfrt!s8$zi2{3HR!s3%{f1!&ci:!sF$hi2|4Hms!sT%|!sT'!&eb:i2}2!t$&}!t$+!&eh3!w=$ji2~4Hok!za%~i303HGapB2130fdf5!&dq%~i312_HpB0131!t{Bni322E1!sR$2!$;5&9`O1!#T|/9XQ!#S:8g01kZ!#H>dGfCp+01Xp!#N2$f7!#H@9Zp!#PH&Y!#H@1m!$$u3!%%|S!$/xD!'2;\!'`{'3D!'`s+9!$X0E!$GL,!&R=Y5?!+=>,9{!+:}N!s+$!#}7-!$16&1pf!uA&!&_X$N!#8a$!+1w$pf3!sB&!#6e'!s+/!$Dz4!#:1$SQ2|!#>'$Sfbf3fffo!&qQ1F!#K&=H!#Mj&]!#Mj,]!#Mj+D!#H[;9Y!#>7%!#MU5D!#HIE!#UV,g01m1S9|!vM%g01mNS9}!sF&O2S9~O3g01ndS:!vq+~O3!#Kc5S!#N#WIQ9^fE!u`=_!#@q<E!u`F!#[U,Q!u['Q!uV%SfbO2S:1O3Q!uQ+:1!uQ75_fK!#PX>!#ko,!uC$!#]}3Q3Tfb!tB$!&1#91_f9!#Cg%\!#Cg,:!yr$Ufd!#{qG!$~]59^fG!vz<:2!vz=G!vzE!tk/!vz3!+4r$:3!vz03!vz7!#lG4!#OB6LQ9^fH!#OB;9a!u@=H!#O0E!#\O%e!u@6VfeO2S:4!u@04!u@5iQ!#mf2!#OK,MQ9^fI!y-9fp+01W!y-=!#Tv'fh!#w%J!v@'NQ9^!#Z82!#O|&9c!vL8!#YsC4!t]0!vL3YfhO2S:5!vL05!vL5n!#Wr5Q!#OhBa!#Mv0Zfi!tP6ZfiO2S:6!tP06!tP5pQ5_fR!#P-=QQ9^fM!wz9jp+01[!wz=AQ!#Tg%fl!}pF!#Pb8!#V]%fk!u[6\fkO2S:7!u[07!u[5tQ5_fU!#Pt=TQ9^fPf9Q9ifP!ub9mp+01^O2S:8!#ok7:9Q1_fDQ!#TB%fo!#rQ@5f0!+D0&T!t$$fm!#qP$!u}8:Q!#VS%fn!u}07N!uq/7NO3O!&s/$_f1Q:8g01oA!t++O6!t'99Q9h!sK&!t'0:9!vv09!vv$8nfn!tX$!#sw-!s8&3Q3T!sD+!#sx$o!v'$!#sz1pp+01a!#s|:!&Bf8!#kY-g!#kY%!yr$bp+01ep+01fQ9gO5O3S::Q1UfI!|=&!+K?-:;!sT$!#JV$1!&AU=!vG8?!#Uu&fs!vG0!#qy'!y,7<!vc0<!vc$!|j'@!#9{,;!#7a<W!#s753!}&;K!um&n!#3+0gfv!#riF{!s+$!#ro+q!w%$O3S:=!wL3e!wL&!wB$`p+01c!v;$Q9e!wL%>Q1UfG!t]&!+P[-:?!sT$frQ1!&Dy-!w:P7E!{`0E!vv$2NQ!xj'!xX/!t2'!$8;,!#\<1!'2[-:@!#aI<:A!,-=$JQ:@p+01ffu!u:/5f!$[-0i!vA&i!u8$p!zq'hQ9j!vA%BQ1Uf!#}s&!'y`-:C!sO$fw!u5/!#]A&Df[fM!s[%2!,O:-:D!t;$fx!s[+!#]R;2!#\9$!#]R0S:EfSf4Q12Q:!,OD$O2S:FfxfEf\fN!x5$fy!t'+fTf5f0Q9z!~;$2Q4;!{v'NQ6qQ6sQ6pQ!'&0'3f!$yN&!#7$$Q6tf0!#R:'!zH$!s#%pB!,][,:G!sz&6!,`R$!'%$%S:Hf0fzQ13!$Tm6!#PMu!%SmO9F!#NfSB!$UY39HQ5E!vi$af5O2Q5J!#NQF!s+$d!#NW'!'/-%:IQ1pf|Q3D!~k%mf|fMp!%T$&!'/A1!y&&hO4S:J!x-&4;Q82O3S:K!'<s&;Q2GQ!,>1,p+01l!#cB9l!#cB'l!#cB%S:LO2S:MQ!'nX-{O2S:NQ12f{!u,&OO2S:PQ!#cC2RO2S:QO2S:R!#\m&!+X|$~f0!$%~/{!tL&S:S!#\fDS:T!#\i&!#<1$!#}9$p!#h;$!{<$!u#%9v!s2$!tJ3Q3T!#bk$l!#AG8!t'0R!+]V/!t%+:L!t%37N!tc2!#gV1k!w::kO2S:U!w=&k!vn&VO2S:W!#E9$:W!t94EO3S:XO2S:Y!#f}'9uQ!#e;&m!yC%!#e;3:WQ:Y!s/$UQ:V!s^&6UQ6Vf0Q:I!sa-!'Ta5Q6WQ!'RP+!sR$O2S:Z!s\;!#cD$:RQ:X!#cD%:QQ9xQ!#c5-E!#c5'!#B:$k!v/&g01ob!s2%1O6fzf8O6Q8K!$V?,!#bP$!#5;-O5e!+t8$fyO2S:[f1!#bH+!s-$~p!#`:F{!s+$ni332E!x8$33!#`@&:=O!ys%!#;v%!#;d0!&Xo'!#;dPF!#;d/F!#;d@!t2%!#;d,!#;,:!t[&5f1Q!#:Y&!#:G0!sp&!#:G0!#:50SQ2WQ1tQ!#9b%!#9U8SQ2W!#9U%:JQ!#3|4!|<&!~y5SO2S:\O2S:]!{?'FQ!~74!#:Q$3T!%eq$!|9$^Q4;Q:GQ:Hf0!#3>%!$g@8!s%+!$cI%!';E4uO1O2Q!';1+:_!sR&!s/~!s/~!s/~!';1~!s+%3}f6Q!'y,&!%Eb'!sD'6>!+RU0!#>fB!#f-@8!xu$!'xY+!'GB'!#>yC!$rt[!+-H+6S:!'[-C!#jD^!'x9]!#ttE!u>+Q!'xHF!ven38!';r0:aO6S:b!tPD!szE70!sz+c!#{S+!'vE^!teE!ux::c!%H[,!'up_:a!uA0!#G\C!'uQ+:`!%F5-O!%F;b!'uA%pB!'u9?12Q3B!$yR$!$#2$!'Wi$!$q1&5GQ!#H-$9!#AI$45f;!sR+6Q!'s{67f;O!'tT97!sW88f<O!'tT<6R!'tT/!sY%9f:!sY-!s+\!$rt6!'t9@p+01n!#DY%dQ1pf}Q3DO2S:ep+01o!#B%&25!#PT&1nf}f4f;!#=S$Bp!$P}&!$F`$p!#xe&\!'tW0!#K#+!#J|+:^!%3k$!#Jy:m!#Fe0:ZQ:I!#jA'~!s9$!#>/,!#G[6!#>q-!sR0FO3S:fO2S:g!#Ft6n!uL$!#Ft5PQ:g!s/$NQ:O!%#j1:dQ!vS%nf}!v9,!'mYD!'[_?!#:p%~!'NR%!%Y/E?!#9p|!+f0'!%U>D!#9mD!u6E!'vx$!t6B<!sU0!#3l_!%R{3!+%d'1f4!#3J112Q16f5!#Z#+f4O2Q6!+|D%Q6M!%SJ$2|O2!}k^B!ym$!zP'!}:&!}5/A!yz%:!#MD5]Q:f!#MD&\!#MD2F!#MD':S!#Ly,!#M-=SQ2WO5eQ!#L|bp!#Lv'!${g;@!'fV$!${i-212{!#i\%!%C1$!$1KC!s+$!$1CC!s+$!$1=C!u0-2!u0@I!$}q0!#Mt'BQ7Wf[O1f>!#m~59W!#Wf/!$dJ$!$ZfJ!$at&U!#fx0Nf]!#fx'S:h!#f{8e!tnC!$cT$Lf[O2Q!sk<!ua$\O;i344Hfra!vE$4!s+$0!$68C353HC!sY%5!sSE64Hms!sT%6!xHCi372m!sR%7!xN?!sR%82R!sR%8!sR=i393ARMpB213!'KH$s!s+$nQ7:Q7AO6O;i3:4Hfrd!sq$:!t'$u!uME;4Hms!sZ%;!uME<2R!sR%<!zuCi3=5Hcas!wi$3!#5^$!'vz4!xE&5!{10ji3>2s!sn$3>i3?3IHn!s3$?!sl$R!sr&3_Q3lO6!y^+bQ1^faQ3h!ys$_f`fef_!,dx&O7g020D!s;1!$8G5fgfZff!$8>0!#;~5!+{Z,!%83E!+y5C!+v/D!+tCD!+stD!&9V,9G!#:M[!#:G05EQ5IQ5MQ5PQ5Q!%AW-5!#9sY!,JX%`!'T+$af`f]f=fEfFfJfN!'T+0O9!#8~%ni3@3R1'!zY$@i3A2R!$?L$A!{g?2!{9$B3Bc!#6]$Bi3C2Bk!s2$C!|HED2Bc!sR$D!sREE3Bpl!sS$E!t`EF3Bc!#`A$Fi3G3Bc!uB%G!t5EH3Bc!s3$3H!sSEI3Bm!uo%I!~'7!sS1J3Bmx!sS$J!sS?!u7%K4Hmc'!}i$K!sg$G!s+$!++k$I!s+$!,ZD$!sD%!-A7S!s+$M!s+$!-A&%i3L2I!$E[$!st%9f0O!s`%9o").
Qed.
End Level.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition send_tree_safe : Prop := OK ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).

Lemma PURE0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.PURE ds.
Proof using HBR0 Hbinv.
  pose proof HBR0 as HB. destruct HB as (_ & _ & Hlens & _ & Hplen & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.PURE. split; [exact Hbinv|]. split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [exact Hplen | exact Hlens].
Qed.

Lemma send_tree_SL : send_tree ds t mc = SL ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).
Proof using .
  unfold send_tree, SL, SendTree6_1p.cnts0. cbv zeta. replace (mc + 1 - 0) with (mc + 1) by lia.
  destruct (L 0 =? 0); reflexivity.
Qed.

(* [comment removed for export] *)
Lemma frame_keep : forall m1 m2 a v,
  agree_out GI m1 m2 -> cell DPImg.psegs m1 a 8 v -> SP <= a -> a + 8 <= sp -> cell DPImg.psegs m2 a 8 v.
Proof using HLb Hfr80.
  intros m1 m2 a v Hag Hc Ha1 Ha2.
  pose proof Hfr80 as (Hsp' & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  apply (cell_agree_out DPImg.psegs GI m1 m2 a 8 v Hag); [| lia | cbn; lia | exact Hc].
  unfold SendTree6_1p.GI. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_nil.
Qed.

Lemma mapped_keep : forall m1 m2,
  agree_out GI m1 m2 -> mapped m1 SP 80 -> mapped m2 SP 80.
Proof using HLb Hfr80.
  intros m1 m2 Hag Hm x Hx.
  pose proof Hfr80 as (Hsp' & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  rewrite (Hag x).
  - exact (Hm x Hx).
  - unfold SendTree6_1p.GI. intros [H|[H|H]]; cbn in H; [lia | lia | exact H].
Qed.

Theorem send_tree_run : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  send_tree_safe ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_send_tree) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ BRm m' (send_tree ds t mc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_5p.FXG.Walk.PURE (send_tree ds t mc)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r ST_CLOB = false -> getr R r = getr regs r).
Proof using HBR0 HLb Hbinv Hdl Hfr80 Hlen Hmc.
  intros regs P10 P11 P12 P2 P1 Hsafe.
  pose proof PURE0 as HP0. pose proof Hmc as Hmc'.
  destruct (pro_blk _ _ _ _ _ _ _ _ _ _ _ HH regs P10 P11 P12 P2 P1 HP0) as (R1 & m1 & Hms1 & HC1 & HH1 & Q1 & HF1 & HM1 & Hfr1).
  pose proof (L_facts 0 ltac:(lia)) as [R0 R0']. specialize (R0' ltac:(lia)).
  assert (HB0 : BND (-1) (L 0) 0 (fst cnts0) (snd cnts0)).
  { unfold BND, cnts, SendTree6_1p.cnts0. destruct (Z.eqb_spec (L 0) 0); cbn [fst snd]; [repeat split; lia|].
    replace (L 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  destruct (level m1 (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 m1 ds (-1) (L 0) 0 (fst cnts0) (snd cnts0)
              HC1 HH1 ltac:(lia) HB0 eq_refl Hsafe) as (R2 & m2 & Hms2 & HC2 & K2 & Hfr2).
  rewrite <- send_tree_SL in HC2.
  pose proof HC2 as (HB2 & HPU2 & HAG2).
  destruct HF1 as (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & U).
  assert (HF2 : FRAME m2 [bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18);
                          bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21);
                          bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24)]).
  { unfold SendTree6_1p.FRAME. repeat (split; [apply (frame_keep m1 m2 _ _ HAG2); [assumption | lia | lia]|]). exact U. }
  destruct (exit_blk _ _ _ _ _ _ _ _ _ _ _ HH R2 m2 _ _ _ _ _ _ _ _ _ K2 ltac:(rewrite (Hfr2 1%bv eq_refl); exact Q1) HF2 (mapped_keep m1 m2 HAG2 HM1))
    as (R3 & Hms3 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E2 & Hfr3).
  exists R3, m2. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
  split; [exact HB2|]. split; [exact HPU2|].
  split; [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 2%bv); [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 8%bv); [rewrite E8; apply zw_u|].
  apply (frame_fix R3 regs 9%bv); [rewrite E9; apply zw_u|].
  apply (frame_fix R3 regs 18%bv); [rewrite E18; apply zw_u|].
  apply (frame_fix R3 regs 19%bv); [rewrite E19; apply zw_u|].
  apply (frame_fix R3 regs 20%bv); [rewrite E20; apply zw_u|].
  apply (frame_fix R3 regs 21%bv); [rewrite E21; apply zw_u|].
  apply (frame_fix R3 regs 22%bv); [rewrite E22; apply zw_u|].
  apply (frame_fix R3 regs 23%bv); [rewrite E23; apply zw_u|].
  apply (frame_fix R3 regs 24%bv); [rewrite E24; apply zw_u|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
