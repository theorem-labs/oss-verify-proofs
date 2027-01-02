(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface Z_drep Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_DInstance UW_Par_stmt UW_Par_slide UW_Par_top UW_DA_Path4
  UW_DA_Close4 UW_Br_qz UW_DPBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require UW_DA_ParamsBr UW_Br_dpq.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UW_DPSpecsI () := KReplay.lz_vm "##H\C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzUW;UW_DPBridgeAdparams_spec_inst!t8mDA6Br_qzd5dinvq!u9uSpecsI=!u9'in_g4I!t4i1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>t!tw@1!y8o>UW_DA_P!y1$BrB!y;'path_introC!wl75proj1!{jspat4dinvI!|ju2QZ00C!{[x8set_strm!t,j3GzW9DInstance9call!t,o!u427ds!t+$K!xU19Datatypes4list!z3q;UW_Par_stmt>!z0/4P!#5TsA_Path4;defl!t2$g4!zunP8DP_ModelB!#5Q%!|X%_core!uBo9UW_Br_dpq!#7n'!#8|$!w};3f!#:Bn!#3/3<!#;W'trmI!yR<prod00!#9cx5cstrm!#9=92eq!~N{:cs_next_in!t/y;cs_avail_in!uS3Peano2le00!xh<6length!us}out_rev!#:_;6to_nat!tOy<!v;+out!#>+<sub!tn=of!tn$!|I<snd!#;<73no!uLz9ds_status!vTzFINISH_STATE!~u~!~u+live".
Open Scope Z_scope.

(** deflateParams on the patched UBSan link, closed *)
Lemma dparams_in_g4 : deflateParams_in_stmtg4P defl_pathg4.
Proof. exact (deflateParams_spec4U deflate_in_g4 slide_hash_specU). Qed.

(** DP_Bridge's four model facts at [dinvq] (GzOblC's [gm_dp], at the U files) *)
Local Ltac dp_fact :=
  first [ exact dparams_in_g4
        | solve [ let Hq := fresh "Hq" in
                  intros ? ? ? ? Hq ? ? ?; cbv zeta;
                  lazymatch goal with
                  | |- dparams_path4P _ _ _ _ _ _ =>
                      eapply UW_DA_ParamsBr.dparams_path_intro; first [exact (proj1 Hq) | eassumption]
                  | |- _ /\ _ => eapply UW_DA_ParamsBr.dparams_strm; first [exact (proj1 Hq) | eassumption]
                  | |- _ -> _ => intros ?; eapply UW_DA_ParamsBr.dparams_live; first [exact (proj1 Hq) | eassumption]
                  | |- _ => eapply UW_Br_dpq.dparams_dinvq; eassumption
                  end ] ].

Section DPSpecsI.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** the env laws *)
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis L_img : law_heap_img addr env 0x10000 0x63000.
Hypothesis L_loimg : law_lo_img env 0x63000.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.
(** the instance's return, deflateParams' model function, pc and stack budget *)
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis GDP : forall d ao level strategy, gd_params gops d ao level strategy = gd_params_of d ao level strategy.
Hypothesis CPC : cpc_of CDeflateParams = ZU_DEFLATEPARAMS.
Hypothesis CSTK : ZU_DPARAMS_STACK <= cstack_of CDeflateParams.

Theorem dparams_spec_i :
  dparams_spec usegs gops cpc_of cstack_of addr (zrdf addr dinvq) d_tin d_tout dblocks env frame.
Proof. ltac2:(KReplay.run1z_chk (kr_t_UW_DPSpecsI ()) [] "##6bp%1p'2g0000p,2Stp,3ptrp,2ISp,2Clp,4gopsp,4addrg001ZS10p,3envp,5framep,4L_mip,5L_stk!s-%ep!s-$ownp,6L_heapp,7L_relro!sA$img!s8$lo!s0$5L_pos!sr$spg0033g004YS11g006?S12Q!s%&0f3O!s;$]S13g0078S14g007Tg0081g008NS15g008lg009QS16O1O1Q!s:$:6S17Q!s%,!sA$!s$&2S18O1S19f3O2g00:[S1:f3Q18O2S1;O2S1<Q1<Q13Q!t@$;7S1=f3O2Q!sC%>g00;Uf7f6f5f4g00=CS1?g00=^S1@f7!u,$?6S1Af7O1f3O3S1Bf2f1f0O8g00@NS1Cf7g00AmS1Dg00CLS1E!s_&DjS1FQ12O1f4O3O2S1GQ!v<$EJg00G1Q!sD'7f6g00HUS1Hf0f7f6O3f0O6i202x0pB2120ei212H1pB0121i222H0!s2$2i231H!s1$3i242Hq!s2$4i252ao!s2$5i268strategy!s8$6i275level!s5$7i281x!s1$8Q11Q!x$2Q!vb&>g00J=!vK'f!tq$Q10g00KaS1I!s`'HQ1Gf6f5O3S1JO3O1e!u'%!t}%!tx%!tr%!tl%!t`%!tW%!tRHL>!tR'Q1B!tS%Jg00Mf!s^%O2Q1EQ!t^'f0O!z;%NFQ!z;$OdS1KQ12g00P>f0O1Q1=O3!y8$!s=&Q_!s=/g00SAg00S[!sD%T;f0!z8%Lg00U\f6O1O2!sf/V<f0!tA$W_!xF$X<Q1LO1O2!t5&4Q19g00X\!tp&1O3S1MO2Q1:Q1M!zz$!s$,i292c1!xr$9i2:1r!s1$:!vrsY9S1N!u8+YRS1O!{'&[2S1PO3O1S1Qg00\Uf8!wE%Q1?Q1@f8O1Q1Af8!{K%!|$$7i2;2H!te%;Q1QQ!t%'Q1OQ!y?0Cf8Q1DQ1E!sm%!{u&5O3O2!{m%O!tv$!tN$pB1000!uoTp,4GRETp,3GDPp,6cpc_ofp,9cstack!s2$3CPCp,4CSTKONo").
Qed.

End DPSpecsI.
