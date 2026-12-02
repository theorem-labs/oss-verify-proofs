(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Bool List Strings.String Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsModelSA.

Import -(notations) DslState DslBytes DslRun DslZlibS ZIface DeflateState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDZ := (DS -> Monad.M PStateA (Z*DS)).
Definition line (lv wb ml st pl rcv:Z) :=
 s "def_new lvl="%string ++ sdecZ lv ++ s " wb="%string ++ sdecZ wb ++ s " ml="%string ++ sdecZ ml ++ s " st="%string ++ sdecZ st
 ++ s " plain="%string ++ sdecZ pl ++ s " rc="%string ++ sdecZ rcv ++ nl.
Definition width bs wr := if wr =? 0 then bs+8 else if wr =? 1 then -8-bs else bs+24.
Definition arguments lv ml st bs wr :=
 (-2+Z.of_N lv, Z.of_N ml, Z.of_N st, ZArmsGen.wb_of (8+Z.of_N bs) wr).
Definition draw d : Z*DS :=
  if d_fe d<=?d_pc d then (0,d) else (Prelim.znth (d_prog d) (d_pc d),sd_pc d (d_pc d+1)).
Definition choice (n:N) (d:DS) := let '(u,d') := draw d in (if (n=?0)%N then 0%N else (Z.to_N u mod n)%N,d').
Definition read5 d :=
 let '(lv,d1):=choice 12 d in let '(ml,d2):=choice 11 d1 in let '(st,d3):=choice 6 d2 in
 let '(bs,d4):=choice 8 d3 in let '(wr,d5):=choice 3 d4 in (arguments lv ml st bs wr,d5).
Lemma numeric lv ml st bs wr : 0<=lv -> 0<=ml -> 0<=st -> 0<=bs -> 0<=wr ->
 arguments (Z.to_N lv mod 12) (Z.to_N ml mod 11) (Z.to_N st mod 6) (Z.to_N bs mod 8) (Z.to_N wr mod 3) =
 (lv mod 12-2,ml mod 11,st mod 6,width (bs mod 8) (wr mod 3)).
Proof.
 intros. unfold arguments, width,ZArmsGen.wb_of. rewrite !N2Z.inj_mod, !Z2N.id by lia.
 change (Z.of_N 12) with 12;change (Z.of_N 11) with 11;change (Z.of_N 6) with 6;change (Z.of_N 8) with 8.
 replace (Z.to_N wr mod 3)%N with (Z.to_N (wr mod 3)) by (rewrite Z2N.inj_mod by lia;reflexivity).
 assert (wr mod 3 = 0 \/ wr mod 3 = 1 \/ wr mod 3=2) as cases by (pose proof (Z.mod_pos_bound wr 3 ltac:(lia));lia).
 destruct cases as [E|[E|E]];rewrite E;cbn [Z.eqb N.eqb Pos.eqb Z.to_N];replace (-2+lv mod 12) with (lv mod 12-2) by lia;f_equal;lia.
Qed.
Section Model.
Context {rc:RunConst.runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition file z ds wb : MDZ := bindD (DslPrimD.dsl_hput DslZlib.Lz killD 3 (Some (ZO_def z ds)) (wb+64)) (fun _=>retD DSL_OK).
Definition failed z : MDZ := bindD (ZArmsGen.note_msg psa_so set_so_psa z) (fun _=>retD DSL_LIBERR).
Definition after_note wb os zr : MDZ := match os with
 | None => failed (zr_strm zr)
 | Some ds => if zr_rc zr=?Z_OK then file (zr_strm zr) ds wb else failed (zr_strm zr) end.
Definition after_init lv ml st wb (pl:bool) (r:option deflate_state*ZRet) : MDZ :=
 let '(os,zr):=r in bindD (DslZlibDS.znote psa_so set_so_psa (line lv wb ml st (if pl then 1 else 0) (zr_rc zr))) (fun _=>after_note wb os zr).
Definition initialize lv ml st wb0 (pl:bool) : MDZ :=
 let wb:=if pl then 15 else wb0 in
 bindD (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>if pl
     then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
     else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED wb ml st)) (after_init lv ml st wb pl).
Definition allocate lv ml st wb0 pl : MDZ := bindD (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz 112)
 (fun ok=>if negb ok then retD DSL_SKIP else initialize lv ml st wb0 pl).
Definition select lv ml st wb0 : MDZ := bindD DslPrimD.dsl_flag (allocate lv ml st wb0).
Definition reads : MDZ := bindD (DslPrimD.dsl_choice 12) (fun lv=>bindD (DslPrimD.dsl_choice 11) (fun ml=>bindD (DslPrimD.dsl_choice 6) (fun st=>
 bindD (DslPrimD.dsl_choice 8) (fun bs=>bindD (DslPrimD.dsl_choice 3) (fun wr=>let '(l,m,t,w):=arguments lv ml st bs wr in select l m t w))))).
Lemma choice_bind {B} (n:N) (k:N->DS->Monad.M PStateA (B*DS)) d s0 :
 bindD (DslPrimD.dsl_choice n) k d s0=k (fst (choice n d)) (snd (choice n d)) s0.
Proof.
 unfold DslPrimD.dsl_choice,DslPrimD.dsl_u8,choice,draw,bindD,pureD,retD,mbind,mret.
 destruct (d_fe d<=?d_pc d);reflexivity.
Qed.
Lemma run_reads d s0 lv ml st wb d' : read5 d=((lv,ml,st,wb),d') ->
 reads d s0=select lv ml st wb d' s0.
Proof.
 unfold reads,read5.
 do 5 (rewrite choice_bind; lazymatch goal with |- context [choice ?n ?d0] =>
   destruct (choice n d0) as [?v ?next] end;cbn [fst snd]).
 intros H;injection H as <- <- <- <- <-;reflexivity.
Qed.
Local Opaque bindD retD DslPrimD.dsl_hput DslPrimD.dsl_choice DslPrimD.dsl_zalloc DslPrimD.dsl_flag ZHooksD.zliftD DslZlibDS.znote ZArmsGen.note_msg.
Lemma program d : ZArmsGen.op_def_new (amallocD resv) afreeD psa_so set_so_psa d = reads d.
Proof. reflexivity. Qed.
End Model.
