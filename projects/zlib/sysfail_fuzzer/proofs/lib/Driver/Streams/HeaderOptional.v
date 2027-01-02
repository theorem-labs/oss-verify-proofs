(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderFields DefHeaderModel HeaderTake.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD DslMonad KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope. Local Open Scope dmd_scope.
Module M:=DefHeaderModel.
Section Optional.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Variable r:M.ready.
Variables (text:bool)(time:Z)(os xf:N)(crc:bool).
#[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).
Definition name (ex:option(list Z)):MDA Z :=
 M.Tail.hdr_name8 (amallocD resv) psa_so set_so_psa (M.index r) (M.original r) (M.state r) (M.stream r) (M.number r) (M.rewound r) text time os xf crc ex.
Definition comment (ex nm:option(list Z)):MDA Z :=
 M.Tail.hdr_comm8 (amallocD resv) psa_so set_so_psa (M.index r) (M.original r) (M.state r) (M.stream r) (M.number r) (M.rewound r) text time os xf crc ex nm.
Definition finish (ex nm cm:option(list Z)):MDA Z :=
 M.Tail.hdr_hset8 psa_so set_so_psa (M.index r) (M.original r) (M.state r) (M.stream r) (M.number r) (M.rewound r)
  (M.Tail.hdr_rec8 text time os xf crc ex nm cm).

 
Lemma finish_filed ex nm cm d st :
 let gh:=M.Tail.hdr_rec8 text time os xf crc ex nm cm in
 let id:=zt_next_hid (d_t d) in
 let registered:=sd_t d (snd (zt_new_head (d_t d) gh)) in
 let '(ds',code):=DeflateApi2.deflateSetHeader_m (M.state r) id in
 let filed:=sd_h registered (set_nthN (M.index r) (d_h registered)
    {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def (M.stream r) ds');h_n:=M.number r|}) in
 let line:=SU_A08_T.dheader_line8T (DslZlib.WB_OF (M.original r)) (GzHeader.gzh_extra_len gh)
   (match nm with Some _=>1|None=>0 end) (match cm with Some _=>1|None=>0 end)
   (GzHeader.gzh_hcrc gh) (M.rewound r) code in
 finish ex nm cm d st =
   (bindD (DslZlibDS.znote psa_so set_so_psa line) (fun _=>retD (ZArmsD.rc_okZ code))) filed st.
Proof.
 intros gh id registered. destruct (DeflateApi2.deflateSetHeader_m (M.state r) id) as [ds' code] eqn:result.
 unfold finish,M.Tail.hdr_hset8,ZArmsGen.hd_new,DslPrimD.tget,DslPrimD.tput.
 unfold DslPrimD.ret,DslPrimD.modify,bindD,pureD,retD,modifyD,getD,putD,Monad.mbind,Monad.mret.
 cbn [ITree.ebind ITree.bind fst snd]. fold gh.
 cbn [zt_new_head ITree.ebind ITree.bind fst snd]. fold id. rewrite result. reflexivity.
Qed.
Definition duplicate (lit:list Z):MDA (option (list Z)) := dsl_dup (amallocD resv) DslZlib.Lz lit 0.
Definition optional (present:bool):MDA Z :=
 ex <- (if present then lit <- dsl_take DslZlib.Lz 256 ;; duplicate lit else ret None) ;; name ex.
Lemma fields : DefHeaderFields.after_crc resv r text time os xf crc = (fe <- dsl_flag ;; optional fe).
Proof. reflexivity. Qed.
Lemma take_some d st : optional true d st =
  (ex <- duplicate (fst (HeaderTake.result d)) ;; name ex) (snd (HeaderTake.result d)) st.
Proof.
 unfold optional,bindD,Monad.mbind. rewrite ArmKitM1SA.dsl_take_runA. reflexivity.
Qed.
Lemma take_none d st : optional false d st = name None d st.
Proof. reflexivity. Qed.
Lemma duplicate_alloc lit w : Z.of_nat (length lit)=w -> 0<=w<=256 -> Forall (fun v=>0<=v<256) lit ->
 duplicate lit = (ok <- dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N w) ;; ret (if ok then Some lit else None)).
Proof.
 intros len range bytes. unfold duplicate,dsl_dup. cbv zeta. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N.
 replace ((65536 <? lengthN lit) || (65536 <? 0) || (65536 <? lengthN lit + 0))%N%bool with false
   by (symmetry;rewrite lengthN_length;apply orb_false_iff;split;[apply orb_false_iff;split|];apply N.ltb_ge;lia).
 replace (lengthN lit+0)%N with (Z.to_N w) by (rewrite lengthN_length;lia).
 rewrite (DslPrimD.map_byte_of_id lit bytes). change (repeatN 0 0) with (@nil Z). rewrite app_nil_r.
 reflexivity.
Qed.
End Optional.
