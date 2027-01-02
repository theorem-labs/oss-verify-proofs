                                                                                                                   
                                                                                                                                                                                                             
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               
                                                                                                              
                                                                                 
                                                                                                                         
                                                                                                             
                                                            
                                                                                                                   
                                                 
                                                                                                                 
                                            
                                                                                                     
                                                                                                                
                                                                                                         
                                                                                                                       
                                                                                                              
                                                                                                                  
                                                                                                                      
                                                                            
                                               
                                                                                                                
                                            
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq HarnessFacts.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_UwB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_UwC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMemS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwGDm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwLmA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwGDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwUwc. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwGDB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcUwcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcUwKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcUwhookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcUwGDAA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.             
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcUwGDBA () := KReplay.lz_vm "##F&I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t4k6ZIface3arrI9!szZ3J6S8ISLayout7is_ptrs00C56Stdlib6ZArith6BinInt1Z3lebC!vEx8is_wsize!wj,4Init9Datatypes4bool!tj?eqbK!xO?1!u0y:iset_whave!t/~_wnext!t/~!wD%!z\s5shl32!w]@!sD>8positive03!z4~bits!z425Logic2eq00!zN=list00C!}2h8isl_vals!u^y9!xP$head!t-y;!yX%indow!yYs8arr_blit!v9|!u/'!#3`;subC!xu<negb!ujs6wrap32!#7-=t!#7-~!#3q|!t,$have!uQ=add!}&<6option!#<4m4Prog3blk!#><x7codeptr00K!#3h:1K!tHx!#?^1!#;CmHarnessFacts7uw_core!#6>73and!wqn!vw1is_lens!t+}work!{k}codesK!vT<1".
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation mem := (word -> option byte).
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation wz z := (Z_to_bv 64 z).

                                                               
Lemma isl_win_cellsA : forall (M : mem) S p s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX M S p s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 68) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 72) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 76) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 80) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 88) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.q_window p).
Proof.
  intros M S p s H. unfold ISLayout.isl_scalars in H. destruct s. unfold ISLayout.isl_vals in H.
  cbn [MemRel.fields ISLayout.isl_layout] in H.
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  repeat split; assumption.
Qed.

Lemma wr_at_subA : forall (m : mem) A n P k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A n -> A <= P -> P + k <= A + n -> 0 <= k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P k.
Proof.
  intros m A n P k (W0 & W1 & W) H1 H2 H3. split; [lia|]. split; [lia|].
  intros i Hi. replace (P + i) with (A + (P - A + i)) by lia. apply W. lia.
Qed.

                                                                                 
Lemma uw_out_body_lenA : forall wbits wh wn copy body dcb a b bs',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out wbits 0 wh wn copy body dcb = (a, b, bs') -> 0 <= copy < 2 ^ wbits ->
  length dcb = Z.to_nat copy -> length bs' = Z.to_nat (2 ^ wbits) -> length body = Z.to_nat (2 ^ wbits).
Proof.
  intros wbits wh wn copy body dcb a b bs' E Hc Hd Hb. unfold A_updwinStmt.uw_out in E. cbv zeta in E.
  rewrite (proj2 (Z.leb_gt (2 ^ wbits) copy) ltac:(lia)) in E. cbn [Z.eqb] in E.
  rewrite (proj2 (Z.leb_le copy (2 ^ wbits - 0)) ltac:(lia)) in E.
  injection E as _ _ <-. unfold A_updwinStmt.lblit in Hb. rewrite !length_app, length_firstn, length_skipn in Hb.
  cbn [Z.to_nat] in Hb. lia.
Qed.

                                                                                    
Lemma uw_out_rangeA : forall wbits wh wn copy body dcb a b bs',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out wbits 0 wh wn copy body dcb = (a, b, bs') -> 0 <= copy ->
  0 <= a <= 2 ^ wbits /\ 0 <= b <= 2 ^ wbits.
Proof.
  intros wbits wh wn copy body dcb a b bs' E Hc. pose proof (Z.pow_nonneg 2 wbits ltac:(lia)) as P.
  unfold A_updwinStmt.uw_out in E. cbv zeta in E. cbn [Z.eqb] in E. revert E.
  destruct (Z.leb_spec (2 ^ wbits) copy) as [L1|L1]; intros E; [injection E as <- <- _; lia|].
  rewrite Z.sub_0_r in E. revert E.
  destruct (Z.leb_spec copy (2 ^ wbits)) as [L2|L2]; intros E; [|lia].
  injection E as <- <- _.
  split; [destruct (Z.ltb_spec 0 (2 ^ wbits)); lia | destruct (Z.eqb_spec (0 + copy) (2 ^ wbits)); lia].
Qed.

                                                                                                            
                                                            
Lemma uw_core_islA : forall LF DF t src e copy p S h,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_vals LF DF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy) h) p S
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_vals LF DF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head t h)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy)))
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy))) p S.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcUwGDBA ()) [] "#&F$p%1p%2p%3p%4p'2g0000S10Q10g000NS11g0024S12Q!s<'3H!s1+4Xg0055S13g006TS14Q!sW$74S15Q13f6O!s5$QS16O2g007oS17g009PS18g00;1S19f6g00<RS1:g00=hS1;g00>FS1<!sd$>kS1=f6O1O2O2Q16!s'&f6n010!s#$2!u+%>O1S1?f3O2S1@Q14Q14g00@JS1Ag00@dS1BQ10!sz$ADS1Cf:f9g00BSS1D!sU$1f0Q17Q!th$D3S1E!s<%Q!uB%8O1!tG$S1F!sL%Q19f8Q1:Q1;Q1<O1Q1=f8!tu48!tu3Gg00EUS1H!vb%FnS1IQ1GO1S1JQ16f7g00HNS1Kf6Q13!s@&LO2Q1LO!tM$M!t+&3Q1MO1O2Q!w='HkS1NQ15g00IIS1OQ1Kf5!sD$0g00J`S1Pf5Q!s>$Q1Lg00K=S1Q!t0&RO2O1S1SO2f5Q1S!u+3T!sE%U!tJ$O1!ux'E!s%$GQ!uD$Q1JQ1Rf7Q1Kf6f5O2Q1T!u%%V!sG'IQ1V!vf$!sL&Q1UO2Q1U!sM%W!s5&3Q1W!uP,Q1Pg00L\S1X!wW-Q!tN$VQ1Og00N;S1Y!s:$!t+$!t{$O2S1ZO1!st$Z!st%8Q1Z!v[&Z!uW-101S1[O1S1\!sT$[!sc%]!u[$[!vO$YQ1\!s~+Q1[!sd1!s4?S1^f2O2f4f3O5Q!z4%!tX$7Q19Q1Df8f2!uj&^!t'%X!s0+Q!s0&!sc%O3f0!zJ&7!zJ+_!{O%Q1AQ!{E&Q1Cf;f:Q1D!wk-!{D/Q19f9!zv29!zv3S1`f9!xs3a!x5-a!x5%8Q1Kf7!u5$aO1S1bO2Q1b!x=%c!zg,c!vq%df3O2f5f4!v%%!tu$!v%-9!}s%e!sY$d!v++d!v++!s0$!sf%!v+%1!uoC!ug'0!ug20!ug5f!uT-fO1S1g!uW2!s;$hO2Q1h!uW%i!uW,i!uW%j!uWA0!uW%k!sY$j!uW+j!uW+j!uW08!#6h$!s%F2g00NXS1lg00O:S1mO1!sJ2g00PLS1nQ1n!sj;!s%'!s8+m!sa+QlS1o!w/-p+01Gp+01F!uV/g00RFfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OVS1pf~O2S1q!vR$!xF3Q1p!xG1Q1p!xH5r!xH-rO1S1sQ16p+01DQ1Kp+01C!t'$!sA$tO2Q1t!xN%u!xN,u!xN%v!wz+v!wz+!s0$p+01Ap+01@O5O2i20:is_reqbitspB0120i21!s:&wrap!s:$1i22;is_self_blk!s;$2i236is_wa!s_%3i247is_bac!sG%4i257is_sane!s7$5i268is_code!sZ%6i277is_wor!sZ%7i287is_len!sH%8i297is_next!s7$9i2:7is_hav!s|%:i2;8is_ndis!sI%;i2<!sZ$len!s7$<i2=!sI$cod!s[%=i2>;is_dist!uq+>i2?:!tK%!s:+?i2@!sO'!sd+@i2A!sO&!s:+Ai2B8is_extra!s8$Bi2C9is_offse!th%Ci2D9!s_%gth!s9$Di2E!vU$!t@'Ei2F!uW$old!s7$Fi2G=is_window!wF+Gi2H9!s=+!s9$Hi2I8is_w!vL+Ii2J!s8$!vM+Ji2K!s8$siz!s8%Ki2L!s8$!tQ+Li2M!tQ$ea!tQ%Mi2N8is_total!s8$Ni2O!x:$he!x]&Oi2P7is_dmax!s7$Pi2Q8is_flag!s~%Qi2R;!x&&dic!tq%Ri2S!xr$!z+'Si2T!xr$a!x>&Ti2U7is_m!w2'U!}rqi2V1in0112V0101V112U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:12912812712612512412312212112!#8pDf0!~z+f0!#:q1!#8s$!s/'!~p$w!~p,w!~p%x!#8@>!#87$x!#3;'x!#3;'x!#87ZQ1lQ!#8,5Q!#8$WQ!#7{D!#6v1p!#6I,pO1S1y!#6I7!sA$zO2Q1z!vW%{!vW,{!vW%|!v4+|!v4+|!#6I4!zW$0!s+$1!s+$!s8%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!},r!}$~!}$Fi2W1b!tQ$W01!#G%$pB212WQ1NQ1!#KE%f!#F2$0Q1Pf4!#KX&3!#IT&_!#C=+7!#C=17!#=s2f7!#E{2}O1!yb$}!sQ$1S1~O2f4Q1~!sO1!#L4$!#L;%!#Gi=!#G`0EQ!#O|19!sl&Q!#GV52!#3b+Q2!s}$Q!s-$S21!#3k%f!s`$!v$'6!v$,!sU$2!u7%22O2f6Q22!t,33!|i$24!t4-4!#4q0!w2$6Q23!so%5O2Q25!s\%6Q!s5$13Q26O!#N&-Q!#M}424!#Ls&Q!t1%!sw%O2S27O1!sj$!w_$S28!sU$7!v1%27!#Ly129O1S2:!sW$9!tC%7Q29!t'&2:!s~+Q29!#Mj?2;!#6t>e!t/$;!#3f&!s0'Q!s0&!#J^-F!xj8<f;!#Jd0!#MX5:!zX2:!zX3S2<f:!wy3=!wr-=!y$&=O1S2>f9Q1Kf8f7O2S2?!y',7!y'-=O1Q2>!x:%@O2f7Q2@!t03A!xM%B!t7-B!y'%!t/%!y'&7Q2A!so%CO2Q2C!s\%DQ!s5$13Q2D!x?%Ef4O2f6f5!w/%!v8$!#L?,:f4O2S2F!sY$E!w8+E!w8+!s0$!sf%!w8%!{M01`!}c&`!}c%!zE&!wV3=f<!wV4!wN';!wN2;!wN5G!v&-G!w;&GO1S2Hf:Q1Kf9f8O2S2I!w;%f0!vC'!uK$GO1Q2H!vI%J!w33K!vU%L!t/-L!w3%!t#%!w3&8Q2K!sh%MO2Q2M!s\%NQ!s5$13Q2N!w3%Of5O2!~t$5!um+!w3-;f5O2S2P!sY$O!w3+O!w3+!s0$!sf%!#R}8!vg7!#RU'g!wP$fO1S2Qf:Q2If8!tw%R!uU-R!uU7f8!uT%SO2S2TQ2S!s^%UQ2S!uW&U!uW%V!uWA0!uW%W!sY$V!uW+V!uW+V!uW0:!#@S&!s%D!#Al~p+01Ip+01H!uB/Q1pp+01AO2S2XQ!#Ay/EQ!#QG+s!w:$rO1S2Y!#BX%Kp+01Ep+01DO2S2Z!s0%!vo$[!wO-[!wO$!sZ0!wU%!sV$!se&O1S2\O2S2]Q2\!sj%^Q2\!w[&^!w[%_!w/+_!w/+!s0$p+0!uU%B!#Bg~!#Bg~!#Bg~!#Bg~!#Bgf!~\T!~T&!#5R&hQ2Q!yX%`!yP%!#a4,2a!#5<8`!sW%bO2Q2!#a;$2cQ!s5$13Q2!#a;$2d!~c>!~Z&!#a2'!s0'Q!s0&!~Z~!~Zk!~MA!~E'2Z!w-'tQ2Y!vU%e!vP%!#bf,2f!~D@Q2e!s`%gO2Q2g!se%hQ!s5$13Q2h!w7%i!vl+i!vl+i!~?~!~?~!~?~!~?~!~?y!#M{8!#B>-!#Kd$Q!#lL%!#B<Lf;!#Xc+;!si%;O1!~|&!#AZ3!sI-!zL%j!#A]2k!zX%l!{?-l!#3G8k!sh%mO2Q2m!s\%nQ!s5$13Q2n!{6%o!#3G>!#AT$o!{Y+o!{Y+oO!#ATS!#[d3Qf0!v#&!#AS&!#X_,2p!uK'!#A;,q!#A;+q!u5%r!#5VDr!u5+r!u5+r!#5V~!#5V~!#[{,yQ1Q!#[c$2s!#5^&p!#@n+t!vj-t!#5P,!#@M,u!#@M+!#kY$2!#kY'!s0'Q!s0&!#@M~!#@M~!#@M~!#@M~!#@M~!#@M8!}U>!#4L+!s?,!#3b$w!y_%x!z&-x!#4;8w!sW%yO2Q2y!s\%zQ!s5$13Q2z!z=%{!~+E{!z`+{!z`+{!~+~!~+~!~+2!}|,!w6'zQ2s!vU%|!vP%}!w--}O!#@\@|!s`%~O2Q2~!se$30Q!s5$13Q3!x0$S31!vl'!s0'Q!s0&!#@\~!#@\~!#@\~!#@\~!#@\~!#@\$!#@p8]!#`B?!#`6,!$2J1!#f70:!zJ$O2S32Q!#`8533!zv,33O1!y}$3O1S34f9Q!#`/9!sO$34!{+$3!~u$Q35!t#36!{?%!s]%Y!s~$7O1Q36!#C%$S38O1!ss$8!{E%8Q38!#]d$38!#d513!#di&1XQ39!sk-Q3!#dn1S3:!#`W=!#`N$3:!|h+:!|h+!s0$!#`N,28!#DrB!wG'8!w;6;!w;&Q2Gf;!v73!#EK+Q3!#E%$!s-$S3<!#EP,Q1P!#`,-!sO$3<!w8%=O2f8Q3=!t#3>!w8%?!w8-?O1Q3>!w8'@!v~&@!vS3A!v~-AO1S3B!s\-C!#E]C3C!vp+C!vp+C!#8H/0Q3!#Hd8>f=!#;4,!vh,!#hR-<!#d&1<O!#p+2<!v&3D!w'-D!w'&DO1S3Ef;Q1Kf:f9O!#nQ,9!w1-DO1Q3E!w1%FO2f9Q3F!t,3G!w1%H!w1-HO1Q3G!vS'I!}'&J!vx-JO1S3K!sK-Lf6O2f8f7!vx%!v%$!#a],<f!si$M!td$L!w%+L!w%+!s0$!sf%!#hC&8Q2JO2S3N!w38?f>!w34!w''=!w'2=!w'3S3O!vs-O!vs&OO1S3Pf<Q1Kf;f:O2S3Q!vv%f0f:!vu-OO1Q3PO2O1!vk3R!vk%S!vk-SO1Q3R!vF'T!tN&U!vk-UO1S3V!sK-Wf7O2f9f8!vk%!ua$!vk-=f7O2S3X!tZ$W!vk+W!vk+!s0$!sf%!#MM8!v[7!#\E0<Q3Qf:!uD%Y!uD-YO1f:!tv'!$B8$S3[!uC-[O1S3\!sJ,]!uBA0!uB%^!uB$]!uB+]!uB+]!uB0<!#AG,!s%A!#BT~p+0!#A7$J!uB/!#gf%CO2S3_!#Ba,8!#\?8H!#A{%!$'E$O2S3`!s0%!vq$a!w:-aO1!sJ&!vq%b!w=&c!w=-cO1S3d!sM0e!vl+e!vl+!s0$p!#h|+!#M|~!#M|~!#M|~!#M|~!#M|w!~+IQ!#g;%3f!yq-fO1!#g%%O2S3g!yo&h!yo-hO1S3i!sK-j!~/>!}~&!$Fe'!s0'Q!s0&!}~~!}~k!}qI3`Q!#fz%3k!vm-kO1!#f_%O2S3l!vm&m!vm-mO1S3n!sK-!#^5'!s0'Q!s0&!}\~!}\~!}\~!}\~!}\u!#fh:8Q2jO2S3p!#@cIf!$,U+f!$,T$f=O1!~/%!#@%4!sI-!#@+6q!zp%r!zp-rO1Q3q!zK's!zp&t!zp-tO1S3u!sK-v!~_?!#?{$!#`o'!s0'Q!s0&!#?{P!#[s9!#@&-w!uB-w!#@&-x!uA&y!uA-yO1S3z!sJ,{!#4yD!#[O'!s0'Q!s0&!#4y~!#4y|!#[O3HQ!#?]/|!vm-|!#?]1}!vp&~!vp-~O1S40!sM/4!#[3'!s0'Q!s0&!#?]~!#?]~!#?]~!#?]~!#?]~!#?]8!}f>Q!#fC%42!yx,42O1!#f1%O2S43!yv%4!$?`'XQ44O1S45!sK-6!}iD46!z?+6!z?+6!}i~!}i~!}i<Q!#f&%4!#]&,47O1!#eg%O2S4!#\p$S4!#\_,49O1S4:!sK-!$Ah'!s0'Q!s0&!#?d~!#?d~!#?d~!#?d~!#?d~!#?d$!#?x7!#]`C3I!#8<,IO1S4<!#[<+4=!#[<=!#[3$4=!yx+=!yx+!s0$!#[3,!#[%C3T!tT-TO1S4>!#X}+4?!#?wC4?!tT+?!tT+?O!#?wK3Z!tN-ZO1S4@!#?+'4A!#4ADA!tM+A!tM+AO!#4A~!#4Au3b!u{-bO1S4B!#>7/!#dh'!s0'Q!s0&!#>7~!#>7~!#>7~!#>7~!#>7~!#>703g!y%-gO1S4D!#V$+4E!|#E!$PN'!s0'Q!s0&!|#~!|#ul!u|-lO1S4F!#U7+4G!uY+G!uY+GO!#U7~!#U7~!#U7~!#U7~!#U7~!#U7+!#U,C3s!yA-sO1S4H!#S`+4I!#:gDI!yd+I!yd+IO!#:gLx!tN-xO1S4J!#:g+K!}fEK!tM+K!tM+K!}f~!}fy}!u{-}O1S4L!#:g/M!u[+M!u[+MO!#:g~!#:g~!#:g~!#:g~!#:g~!#:g343!#M<,3O1S4N!#Q',O!|#E!$`&'!s0'Q!s0&!|#~!|#t48!u|-8O1S4P!#P:,Q!uY+Q!uY+QO!#P:~!#P:~!#P:~!#P:~!#P:~!#P:?!#;77!$2z@3A!$0>D!#M#$3B!yg%!s5%!$09K3J!#Q7C3J!t/%K!t/&!s5$!#Q2K3U!#icDU!t/%V!t/&UO!#<|H3[!#hLD[!t%%\!t%&[!#3W~!#3Ws3c!u4%d!u4&cO!#<1~!#<1~!#<1~!#<1~!#<1~!#<103h!{3Eh!x}%i!x}&h!{3~!{3vm!u4%n!u4&mO!#O$~!#O$~!#O$~!#O$~!#O$~!#O$J3t!#8]Dt!y?%u!y?&t!#8]Jy!|PEy!t%%z!t%&y!|P~!|Pv~!u4$40!u4&~!#8]~!#8]~!#8]~!#8]~!#8]~!#8]144!#MHD4!x}%5!#Jh%4!{3~!{3u4!%:&$4:!u4&9O!#v2~!#v2~!#v2~!#v2~!#v2~!#v2^3I!#KYD!#`I$4<!#5`%!#`N$!#KYKT!#9zDT!t/%>!t/&T!#9zJZ!#9zD!%j6$4@!t%&Z!#9z~!#9ztb!u4%!#P|&b!#9z~!#9z~!#9z~!#9z~!#9z~!#9z13g!{3Eg!x}%D!x}&g!{3~!{3vl!u4%F!u4&lO!#KY~!#KY~!#KY~!#KY~!#KY~!#KYKs!#8]Ds!y?%H!y?&s!#8]Jx!|PE!%b}$4J!t%&x!|P~!|Pv}!u4%L!u4&}!#8]~!#8]~!#8]~!#8]~!#8]~!#8]143!#KYD3!x}%N!#IK%3!{3~!{3u4!$y3$4P!u4&8O!#qQ~!#qQ~!#qQ~!#qQ~!#qQ~!#qQS!s:_!|P28f7Q1!%&F%Q1@!z4$!$Jz$>!$u\+1>O1S4RQ16f5Q!%ku$?O2Q1?!$K-$S!$v;%3Q4S!zf$!st&!%lO,!%l;$0Q1Pf!#||$KQ1?Q1Q!t%&!&8]$4UO2f3Q4U!$]214V!sE%W!t6$O!&8|1!tv'4RQ4T!tn&f3O2Q4V!tm%X!u?,4XO1!u<-4WO2Q4W!sM%Y!s5%13Q4Y!u</!%ix64X!$Mq,XO1Q!tq%O2S4!&8r%4!&8r'4!&8r%4!&8r24[O1S4\!sT$!#rk$17Q4!$v-&4\!s{+Q4!&8oN4]f0O2f2f1!#5c$!xP$!#3U&1Df6f0O2S4!#5l$!$vT'!s0'Q!s0&!sf%O3e!yF8g00Sl!|^'O4S4_!tB>!t9&!%\F'!s0'Q!s0&!t9+i2X1!&'4$Xi2Y1!~Y%Yi2Z1!&$@$Zi2[4copy!s4$[i2\1!&$7$\i2]3src!s3$]i2^1!&$`$^i2_2D!#4?$_i2`2L!s2%`o").
Qed.

Lemma uw_core_tablesA : forall t src e copy,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work t
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes t.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcUwGDBA ()) [] "#&B6p%1p%2p%3p%4p'2g000NS10g0024S11g0000S12Q12g004Xg0055S13g006TS14Q!sQ$74S15Q13f3O1g007QS16O2g007oS17g009PS18g00;1S19f3g00<RS1:g00=hS1;g00>FS1<!sd$>kS1=f3O1O2O2Q16!s'&f3n010!s#$2!tc%>O1S1?f0O2S1@Q14Q14g00UJS1Ag00@JS1BQ!u8$UeS1C!sG$0f0Q17Q!tZ$D3S1D!s<%Q!u4%5O1!t9$S1E!sL%Q19f5Q1:Q1;Q1<O1Q1=f5!tg45!tg3Fg00EUS1G!vT%FnS1HQ1FO1S1IQ16f4g00HNS1Jf3Q13!s@&KO2Q1KO!tM$L!t+&3Q1LO1O2Q!w/'HkS1MQ15g00IIS1NQ1Jf!sD%2g00J`S1Of2Q!s>$Q1Kg00K=S1P!t0&QO2O1S1RO2f2Q1R!u+3S!sE%T!tJ$O1!ux'D!s%$FQ!uD$Q1IQ1Qf4Q1Jf3f!u}$S!u%%U!sG'HQ1U!vf$!sL&Q1TO2Q1T!sM%V!s5&3Q1V!uP,Q1Og00L\S1W!wW-P!tN$UQ1Ng00N;S1X!s:$!t+$!t{$O2S1YO1!st$Y!st%8Q1Y!v[&Y!uW-101S1ZO1S1[!sT$Z!sc%\!u[$Z!vO$XQ1[!s~+Q1Z!sd1!s4?S1]O1Q1C!y1$3Q1AQ!z7'WCS1^Q!sE%^!sE'!sB&XaS1_!sB&_!sB%O2O2f!zK'4!zK+`!{B%!t#+Q1C!wc-!{</Q19f6!zn26!zn3S1af6!xk3b!x,-b!x,%5Q1Jf4!vM$bO1S1cO2Q1c!x5%d!z_,d!vi%e!uy%6!uy0Q1^Q!s@%^!s@'!s=%_!s=&_!s=%!uo'0!uZ:!uR'0!uR20!uR5f!u?-fO1S1g!uB2!s;$hO2Q1h!uB%i!uB,i!uB%j!uB%0!uB5!s@$^!s@'!uB+!s=$_!s=%!uB$5!tQ$!s%G1g00NXS1kg00O:S1lO1!sJ2g00PLS1mQ1m!sj;!s%'!s8+l!sa+Z@S1n!vr>g00RFfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OVS1o!wn1Q1o!wo5p!wo-pO1S1qQ16p+01AQ1Jp+01@!wY$!sA$rO2Q1r!wu%s!wu,s!wu%t!wu$!t3$S1u!wy3!sD$^!sD&vO3S1w!x$-!sD$_!sD&xO3S1yO2g00QlS1z!sK$uO2S1{Q1nQ1wQ1yQ!s=&vO2S1|!s4'xO2S1}O4O4i20:is_reqbitspB0120i21!s:&wrap!s:$1i22;is_self_blk!s;$2i236is_wa!s_%3i247is_bac!sG%4i257is_sane!s7$5i268is_code!sZ%6i277is_wor!sZ%7i287is_len!sH%8i297is_next!s7$9i2:7is_hav!s|%:i2;8is_ndis!sI%;i2<!sZ$len!s7$<i2=!sI$cod!s[%=i2>;is_dist!uq+>i2?:!tK%!s:+?i2@!sO'!sd+@i2A!sO&!s:+Ai2B8is_extra!s8$Bi2C9is_offse!th%Ci2D9!s_%gth!s9$Di2E!vU$!t@'Ei2F!uW$old!s7$Fi2G=is_window!wF+Gi2H9!s=+!s9$Hi2I8is_w!vL+Ii2J!s8$!vM+Ji2K!s8$siz!s8%Ki2L!s8$!tQ+Li2M!tQ$ea!tQ%Mi2N8is_total!s8$Ni2O!x:$he!x]&Oi2P7is_dmax!s7$Pi2Q8is_flag!s~%Qi2R;!x&&dic!tq%Ri2S!xr$!z+'Si2T!xr$a!x>&Ti2U7is_m!w2'U!~aqi2V1in0112V0101V112U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:12912812712612512412312212112!#9D;f0!#4#'f0!#;01!#9G$!s/'6O2S1~!#3u+~O1O2S20!#8l:!s@%!#8l3!s=%!#8lYQ1kQ!#8b5Q!#8]WQ!#8X8o!#70,oO1S21!#707!sA$2O2Q22!v9$23!v9+23!v9%4O1Q!#7$3!s<%vO3S25!v4-!s<$xO3S2!sk${Q1nQ25Q26Q1|Q!#6J$!zX$0!s+$1!s+$2!s+$3!s+$!sD%5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!}-r!}%~!}%Fi2W1b!tQ$W01!#GB$pB212WQ1MQ15!#K^$f1!#Kv$Q1Of1!#Kq&3!#Im&`!#Cs+4!#Cs14!#N734!#FD127O1Q1PQ27!sQ$1S28O2f1Q28!sO1!#LM$!#LT%!#H%4!#Gx0DQ!#P416!sc&Q!#Gn529!|Z,29!t\&9O1S2:!#3l%f3O2!uw,3!uw,!sU$2:!u-%;O2f3Q2;!t,3<!}0%=!t4-=!#4r0!w%$3Q2<!so%>O2Q2>!s\%?Q!s5$13Q2?!#N:/Q!#N542=!#M'&P!t1%!sw%O2S2@O1!sj$@!s5%A!sU$@!v1%2@!#M112BO1S2C!sW$B!tC%7Q2B!t'&2C!s~+Q2B!#Mz?2DO!#K#9!s@%!#K#3!s=%!#K#1E!#Ma?!#Md57!zC27!#FG32Ef7!wm3F!wf-F!xt&FO1S2Gf6Q1Jf5f4O2S2H!xw,4!xw-FO1Q2G!x-%IO2f4Q2I!t03J!xA%K!t7-K!xw%!t/%!xw&4Q2J!so%LO2Q2L!s\%MQ!s5$13Q2M!x3%N!v{%7!v{5!s@$^!s@'!v{+!s=$_!s=%!v{'!{501a!un%1a!}B%!z,&!wA>!w9'8!w928!w95O!um-O!v~&OO1S2Pf7Q1Jf6f5O2S2Q!v~%f0!v-'!ui$OO1Q2P!v4%!#XS22!#Wt$2T!t/-T!vv%!t#%!vv&5Q2!#X}$2UO2Q2U!s\%VQ!s5$13Q2V!vv%W!vv%8!vv5!s@$^!s@'!vv+!s=$_!s=%!#RtBDQ!#RL+g!w2$fO1S2Xf7Q2Qf5!tb%Y!u@-Y!u@7f5!u?%ZO2S2[Q2Z!s^%\Q2Z!uB&\!uB%!#X3%!#A-5!#X-%!#A-2!#X%%!#A-+7!#?m&!s%D!#A-~!#A-'DQ!#Q;+q!v^$pO1S2^p+01C!#A1%Bp+01AO2S2_!s0%!v;$`!vs-`O!#Ae&!sZ+!vy%!sV$!se&O1S2aO2S2bQ2a!sj%cQ2a!w#&c!w#%dO!#At6!s<$vO3S2e!vz-!s<$xO3S2fO!#At'eQ2f!#At~!#At~!#At~!#At~!#Atl!~GK!~?&!#5$&hQ2X!yw%g!yo%h!z[-h!#4j8g!sW%iO2Q2i!s\%jQ!s5$13Q2j!zM%k!~N<k!~N9k!~N~!~Nu!~F'2_!vh'rQ2^!v7%l!v2%m!vh-m!~E@Q2l!s`%nO2Q2n!se%oQ!s5$13Q2o!vq%p!~@8p!~@+q!vl-p!~@+r!~@,qQ2r!~@~!~@~!~@~!~@~!~@q!#M18!#Am-!#J{$P!#k{%!#AkCf8!#Wr+8!s`%8O1!~}&!#A13!sI-!zk%s!#A42t!zw%u!{^-u!#3H8t!sh%vO2Q2v!s\%wQ!s5$13Q2w!{U%xO!#A4:!s@$!#A44!s=$!#A4J!#Zg3Pf0!us&!#A3&y!u?-y!u?'!#@s,z!#@s+z!u%%{O!#5K:!s@$!#5K4!s=$!#5K~!#5Kd!#Z~&2!#H_$oO1S2|!#5S&!#@d,}!vL-}O!#5E+!#@C,~!#@C+!#^L$3!w@$!#5%2!s<%vO3S31!vJ,!s<%xO3S32!#5%'31Q32!#@C~!#@C~!#@C~!#@C~!#@C~!#@C'!}V>!#4A+!s?,O2O1S33!y~$34!zI,34!#40733!sW%5O2Q3!~M%36Q!s5$13Q36!z\%7!~,;!s@%!~,4!s=%!~,~!~,q!}},!vp&22Q2|!v7%8!v2%!#]#,39O!#@R?38!s`%:O2Q3:!se%;Q!s5$13Q3;!vq%<!~O8<!~O+=!vl-<!~O+>!~O,=Q3>!#@R~!#@R~!#@R~!#@R~!#@R~2W!#@f8\!#@J6!#_F,!$1^1!#e;0!}>$!z@$?Q!#_H53@!{=-@O1Q1P!s-$S3Af6Q!#_?9!sO$3!#T<$3BO2f4Q3B!t#3C!{^%D!s]$X!s~$DO1Q3C!#Bn$S3EO1!ss$E!#B}$8Q3E!#]1$3E!#c913F!sk'WQ3F!sk-Q3F!sQ3G!#4W$!#_g4!s@%!#_g3!s=%!#_g02A!#D\9!w;'8!w/68!w/&Q2Of!#jE1S3H!w+-H!w+&HO1S3I!#E:,Q1O!#_F-!sO$3I!w+%JO2f5Q3J!t#3!$:F$3L!w+-LO1Q3K!w+'M!vr&M!vG3N!vr-N!sY0OO!#ED9!s@%!#ED3!s=%!#ED03?!#H?<!vY,!#gG-9!#c419O!#nd29!us3P!vt-P!vt&PO1S3Qf8Q1Jf7f6O!#m:,6!vz-PO1Q3!$<v$3RO2f6Q3!#cI23!#cI$3T!vz-TO1Q3!$;9&3U!|h&V!vi-V!sH0!#c=%9!vi5!#c=%9!vi2!#c=%9!#I/-Of5Q2RO2S3X!vsC!vk':!vk2:!vk3S3!#cV,3Y!v[&YO1S3Zf9Q1Jf8f7O2S3[!v^%f0f7!v]-YO1Q3ZO2O1!vS3\!vS%]!vS-]O1Q3\!v1'^!tN&_!vS-_!sH0`!vS%:!vS5!s@$^!s@'!vS+!s=$_!s=%!#L\?8!#[I59Q3[f7!u+%a!u+-aO1f7!ta'b!u'&c!u'-c!sG/dO!#AV:!s@$!#AV4!s=$!#AV-9!#@I,!s%A!#AV~!#AV$8!#[&8E!#@p%Dp+01CO2S3e!s0%!v:$f!v[-fO1!sJ&!v=%g!v^&h!v^-h!sJ2iO!#AF6!s<$vO3S3j!v\-!s<$xO3S3k!#AF+jQ3k!#Lo~!#Lo~!#Lo~!#Lo~!#Lo~!}i@Q!#e|%3l!z5-lO1!#ej%O2S3m!z3&n!z3-n!sH0o!}l<o!}l9o!}l~!}l}3eQ!#e`%3p!vL-pO1!#eE%O2S3q!vL&r!vL-r!sH0s!}W8s!}W+t!vG-s!}W+u!}W,tQ3u!#eK~!#eK~!#eK~!#eK~!#eK~!#eK$5Q2sO2S3v!#@'@f:!#Wl+:O1Q1Pf:O1!~&%!#?I4!sI-!#?L6w!{4%x!{4-xO1Q3w!zj'y!{4&z!{4-z!sH0!#c#%!#?L5!#c#%!#?L2!#c#%!#?LH!#ZR9!#?S-|!u3-|!#?2-}!u2&~!u2-~!sG-4!$A/;4!$A/840!#4e~!#4eh!#Z'3EQ!#?D-41!vL,41!#>x04!#FQ%43!vO,43!sJ2!$AH74!$AH'4!$AH,4!$AH'4!$AH+45Q46!#?D~!#?D~!#?D~!#?D~!#?D~!#?D'!}a>Q!#du%47!z<-7O1!#dc%O2S48!z:&9!z:-9!sH0:!}d<:!}d9:!}d~!}d~eQ!#dY%4;!vL-;O1!#d>%O2S4<!vL&=!vL-=!sH0>!}^8>!}^+?!vG->!}^+@!}^,?Q4@!#dD~!#dD~!#dD~!#dD~!#dD~!#dD9!#\O:3U!#;|,U!#Z'-4A!}?%!#Z'4!s@%!#Z'3!s=%!#Z'0!#Yy:3^!tE-^!#Wu-4BO!#?O9!s@%!#?O3!s=%!#?OB3b!t?-b!#>\-C!#3v;C!#3v8C!#3v~!#3v^3g!uZ-g!#=g1D!#3/7D!#3/'E!uX-D!#3/'F!#3/+EQ4F!#=g~!#=g~!#=g~!#=g~!#=g~Q3m!yE-m!#U?-4G!{z<G!{z9G!{z~!{zaq!u[-q!#TN-4H!{x8H!{x+I!uV-H!{x+J!{x,IQ4J!#TN~!#TN~!#TN~!#TN~!#TN~2WQ!#TD:3y!y]-y!#Rw-4KO!#:N:!s@$!#:N4!s=$!#:NC}!t?-}!#:N-L!}R<L!}R9L!}R~!}R`42!#FU,2!#:N1M!}T8M!}T+N!uX-M!}T+O!}T,NQ4O!#:N~!#:N~!#:N~!#:N~!#:N~Q48!yE-8!#PB/P!{z<P!{z9P!{z~!{za<!u[-<!#OQ/Q!{x8Q!{x+R!uV-Q!{x+S!{x,RQ4S!#OQ~!#OQ~!#OQ~!#OQ~!#OQ~!#OQ8!#:v7!$0q73!$j\%!$-85!$j\%!$-82!$j\%!$-8C3V!t$%!$'O5!s@$!$'O4!s=$!#PJE3_O!#<]9!s@%!#hV4!s=$!#<]?3c!#3E:!s@%!#u-4c!#3E~!#3E[3h!#3$6!s<%vO3S4T!u9-h!#3$'U!#3$+TQ4U!#;z~!#;z~!#;z~!#;z~!#;z|3n!{><n!{>9n!{>~!{>^r!{>8r!{>+V!u9-r!{>+W!{>,VQ4W!#Nh~!#Nh~!#Nh~!#Nh~!#Nh~!#Nh:3zO!#8l:!s@$!#8l4!s=$!#8l@~!|T<~!|T9~!|T~!|T]43!|T7!s<%!|T$X!u9,!s<%!|T$Y!|T,XQ4Y!#8l~!#8l~!#8l~!#8l~!#8l|49!{>;!s@%!#MK49!{>~!{>^=!{>8=!{>+Z!u9-=!{>+[!{>,ZQ4[!#uY~!#uY~!#uY~!#uY~!#uY~!#uYN3U!{l%!#Kp5!s@$!#Kp4!s=$!#KpF^O!#:&:!s@$!#:&4!s=$!#:&@b!}j;!s@%!#:&4b!}j~!}j]3g!}j7!s<%!}j$\!u9-g!}j+]!}j,\Q4]!#Kp~!#Kp~!#Kp~!#Kp~!#Kp}m!{><m!{>9m!{>~!{>^q!{>8q!{>+^!u9-q!{>+_!{>,^Q4_!#Kp~!#Kp~!#Kp~!#Kp~!#Kp~!#Kp;yO!#8l:!s@$!#8l4!s=$!#8l@}!|T<}!|T9}!|T~!|T]42!|T7!s<%!|T$`!u9,!s<%!|T$a!|T,`Q4a!#Kp~!#Kp~!#Kp~!#Kp~!#Kp}8!{>;!s@%!#Kp48!{>~!{>^!%#i74!%#i'4b!u9-!%#i'4c!{>,bQ4c!#qx~!#qx~!#qx~!#qx~!#qx~!#qxL!s:_!|[01!$|2$@Q!%0j+>!$tI+1>O1S4dQ16f2Q!%i&$?O2Q1?!$K0$e!$u$%3Q4eO!%dx,!%i\,0!s:$2Q1Of0!s9%Q1?Q1P!t%&fO2O1S4gO2f0Q4g!$\W14h!sE%!&,q$O!&6J1!tv'4dQ4f!tn&f0O2Q4!&-P$4j!u?,4jO1!u<-4iO2Q4!%OY$4k!s5%13Q4kO!%g6A4j!$Ms,jO1Q!tq%O2S4lO1!sj$l!sj%8Q4l!v=%4l!$~;14mO1S4n!sT$m!sT%7Q4!$<,&4n!s{+Q4m!sa1!s4?S4!$jn%3!#5n4!$jn%3!#5n1!$jn%3!#5n&e!y1/g00Sl!|:+4S4p!t,<p!t,9p!t,3i2X4copy!~&$Xi2Y1!%|d$Yi2Z3src!s3$Zi2[1!%}5$[o").
Qed.

Lemma uw_core_wsizeA : forall t src e copy, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize t = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits t <= 23 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_core t src e copy) = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits t.
Proof.
  intros t src e copy H0 Hb. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.shl32_1_pow (is_wbits t) Hb).
  unfold HarnessFacts.uw_core. cbv zeta. rewrite H0. cbn [Z.eqb].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct t; reflexivity.
Qed.

                                                                                                   
Lemma uw_twin_freshA : forall s b g body,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwGDm.uw_twinA s b g body
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.uw_fresh s b (fun i => bv_unsigned (nth (Z.to_nat i) body (Z_to_bv 8 0))).
Proof.
  intros s b g body. unfold A_uwGDm.uw_twinA, A_uwGDm.uw_winA, HarnessFacts.uw_fresh, iarr_u8_of, arr_init.
  change (iset_window (iset_window (iset_window_blk s (Some b)) ?a) ?c)
    with (iset_window (iset_window_blk s (Some b)) c).
  f_equal. f_equal. f_equal. apply FunctionalExtensionality.functional_extensionality. intros i.
  unfold init_u8, wrap8. rewrite Z.add_0_l. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  symmetry. apply Z.mod_small.
  pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) body (Z_to_bv 8 0))) as R. change (bv_modulus 8) with (2 ^ 8) in R.
  exact R.
Qed.

Section UwcZ.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_ORDER /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX + 128 <= snd iv.
                                                                                                        
  Hypothesis FAL : forall L RNG st LB (m : mem) c F n, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F n) LB -> F mod 64 = 0 /\ n mod 64 = 0.

  Theorem uwc_okZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcUwcA.uwc_stmtZA AI RESV.
  Proof.
                                                                                                                  
                                
    intros A L RNG d st LB v s c r M F fc lo KD Q x3 x4 x5 x6 x7 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
      x27 x28 x29 x30 x31.
    cbv zeta.
    intros C FP HM Hcp0 Hcp Hput HPC HPR HWS Hw HWB HWN Hws Hwh Hwn Hwl Hwb WD HA RV HCI ECI ERR0 AUW ALO LOS STOP ST
      RLO AEF SCH ALN CFGB ECSP ENF X4 ZA INF LOC BS BZ BI BP K.
    set (copy := ir_out r - ir_left r) in *.
    pose proof (InflCtx6a.ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (InflCtx6a.ia_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (InflCtx6a.ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (InflCtx6a.ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (InflCtx6a.ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (InflCtx6a.ia_NF v C) as (CN1 & CN2 & CN3). pose proof (InflCtx6a.ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (InflCtx6a.ia_CShi v C) as CHi. pose proof (InflCtx6a.ia_hooks v C) as (HK1 & HK2 & HK3).
    pose proof (InflCtx6a.ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (InflCtx6a.ia_d_ZS v C) as DZS. pose proof (InflCtx6a.ia_o_S v C) as OS.
    pose proof (InflCtx6a.ia_o_Z v C) as OZ. pose proof (InflCtx6a.ia_d_sZ v C) as DSZ.
    pose proof (InflMem6a.fa_ofA_bounds (InflCtx6a.ca_sp v)) as (Fa1 & Fa2).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof BS as (pS & AS & kS & INS & BS1 & BS2). pose proof BZ as (bZ & INZ & BZ1 & BZ2).
    pose proof (A_uwhookA.blk_boundsU AI _ _ _ _ _ _ _ _ HA INS) as (SK1 & SM16 & SIMG & STOPb & SBK & SRNG).
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INZ) as (ZIMG & _ & ZTOPb).
                                                                                     
    assert (WRZ : Mem.wr_at psegs M (InflCtx6a.ca_ZP v) 112)
      by (apply A_infwWX.wr_at_of_mapped; [exact (InflCtx6a.la_map_Z _ _ _ HM) | exact OZ | lia]).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INS) as (_ & _ & _ & _ & _ & WRS & _).
    pose proof (InflCtx6a.la_zs _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    pose proof (InflCtx6a.la_sc _ _ _ HM) as Msc. cbn [w_s w_c w_r] in Msc.
    pose proof (isl_win_cellsA M _ _ _ Msc) as (W56 & W60 & W64 & W68 & W72). cbn [ISLayout.q_window] in W72.
    cbn [iset_head is_wbits is_wsize is_whave is_wnext] in W56, W60, W64, W68.
    pose proof (InflCtx6a.la_sh _ _ _ HM) as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk).
    pose proof (InflCtx6a.la_out _ _ _ HM) as Mout. cbn [w_c w_r] in Mout.
    unfold InflCtx6a.IA_CSTK, Callee6a.AM_STK, A_hookStmt.HOOK_STACK_A, ABase.AMALLOC_STACK in *.
    unfold ABase.AIMG_HI, ATOP_MAX, ATOP_MIN in *.
                                                                          
    eapply (A_uwGDm.uw_unset_splitA (amallocD RESV) afreeD req_zc G0 s (ic_outbuf c) (ir_put r) copy KD RNG d st Q _ Hw).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.shl32_1_pow (is_wbits s)) by lia.
    set (dcb := InflA_UwB.fbytes (fun i => arr_get (ic_outbuf c) (ir_put r - copy + i)) copy).
    eapply ZLiftSplitA.implMDA_bindD_fwdA.
    {                                                                             
      eapply (ZcUwhookA.uw_hook_okZA AI RESV G0 L RNG d st LB M F fc (InflCtx6a.ca_CSP v) lo (InflCtx6a.ca_ZP v)
                (InflCtx6a.ca_S v) (InflCtx6a.ca_P0 v + ir_put r) copy (is_wbits s) 0 0 0 (InflCtx6a.ca_opq v) dcb
                (wz InflA_Lv5a.lv5_RU) x3 x4 x5 x6 x7 (wz (InflCtx6a.ca_sp v)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp v)))
                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
      all: try unfold Callee6a.AM_STK.
      -               unfold A_updwinStmt.uwA_geo. unfold amem_rng in Am_Z, Am_S |- *. unfold SymAux.sep in DZS.
        unfold Callee6a.AM_STK, HIGHMEM_LO in *. repeat split; try lia.
        clear - CS3. Z.to_euclidean_division_equations. lia.
      -              unfold A_updwinStmt.uwA_fp, Callee6a.AM_STK.
        pose proof (InflCtx6a.fa_img v RNG FP) as FI.
        pose proof (InflCtx6a.fa_obj v RNG FP (InflCtx6a.ca_ZP v) 112 ltac:(right; right; left; reflexivity)) as FZ.
        pose proof (InflCtx6a.fa_obj v RNG FP (InflCtx6a.ca_S v) 7176 ltac:(right; right; right; left; reflexivity)) as FS.
        pose proof (InflCtx6a.fa_sh v RNG FP (InflCtx6a.ca_ZP v) 112 ltac:(left; right; right; left; reflexivity)) as FZs.
        pose proof (InflCtx6a.fa_sh v RNG FP (InflCtx6a.ca_S v) 7176 ltac:(left; right; right; right; left; reflexivity))
          as FSs.
        rewrite InflMemS6a.nshz8S in FZs, FSs
          by (first [clear - CZ1 CZ3 CS1 CS3; Z.to_euclidean_division_equations; lia
                    | Z.to_euclidean_division_equations; lia]).
        change (112 / 8) with 14 in FZs. change (7176 / 8) with 897 in FSs.
        assert (SHZ : shadow_of (InflCtx6a.ca_ZP v + 56) = shadow_of (InflCtx6a.ca_ZP v) + 7).
        { clear - CZ1 CZ3. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.to_euclidean_division_equations. lia. }
                                                                                              
        assert (SHS : shadow_of (InflCtx6a.ca_S v + 68) = shadow_of (InflCtx6a.ca_S v) + 8).
        { clear - CS1 CS3. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.to_euclidean_division_equations. lia. }
        split; [exact FI|]. split; [eapply rng_sub; [exact RLO | lia | lia]|].
        split; [eapply rng_sub; [exact FZ | lia | lia]|]. split; [rewrite SHZ; eapply rng_sub; [exact FZs | lia | lia]|].
        split; [eapply rng_sub; [exact FS | lia | lia]|]. rewrite SHS; eapply rng_sub; [exact FSs | lia | lia].
      - exact ST.
      - exact (InflCtx6a.la_inv _ _ _ HM).
      - exact (InflCtx6a.la_rt _ _ _ HM).
      - split; [exact (CellBridge.cell_ro_cells_C8 _ M _ _ Z56 ltac:(lia) ltac:(lia))|].
        change (Z.of_nat (cells_size [C8 (wz (InflCtx6a.ca_S v))])) with 8.
        eapply wr_at_subA; [exact WRZ | lia | lia | lia].
      - rewrite <- ZA. split; [exact (CellBridge.cell_ro_cells_C8 _ M _ _ Z64 ltac:(lia) ltac:(lia))|].
        change (Z.of_nat (cells_size [C8 (wz (InflCtx6a.ca_fa v))])) with 8.
        eapply wr_at_subA; [exact WRZ | lia | lia | lia].
      - split; [exact (CellBridge.cell_ro_cells_C8 _ M _ _ Z80 ltac:(lia) ltac:(lia))|].
        change (Z.of_nat (cells_size [C8 (wz (InflCtx6a.ca_opq v))])) with 8.
        eapply wr_at_subA; [exact WRZ | lia | lia | lia].
      - unfold A_updwinStmt.uw_cells. rewrite Hws in W60. rewrite Hwh in W64. rewrite Hwn in W68. rewrite HWB in W72.
                                                                                                         
        apply (InflA_UwB.uw_cells_of M (InflCtx6a.ca_S v) _ _ _ _ _ W56 W60 W64 W68 W72);
          [eapply wr_at_subA; [exact WRS | lia | lia | lia] | eapply wr_at_subA; [exact WRS | lia | lia | lia] | lia | lia].
      -                                                   
        eapply (ShadowKitA.shz0_sub _ M (InflCtx6a.ca_ZP v) 112); [lia | lia | lia | lia | lia | exact Sz].
      - apply A_uwhookA.shz0_6468U; [clear - CS3; Z.to_euclidean_division_equations; lia | lia |].
        eapply (A_uwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_S v + 64) 32 HA INS);
          [lia | lia | Z.to_euclidean_division_equations; lia | reflexivity | lia].
      - exact Hwb.
      - left; reflexivity.
      - lia.
      - lia.
      - lia.
      - exact Hcp0.
      - lia.
      - lia.
      - exact X4.
      - unfold StackA.stk_shz0 in *. replace (InflCtx6a.ca_CSP v - 112 - 4096) with (InflCtx6a.ca_CSP v - 4208) by lia.
        eapply (ShadowKitA.shz0_sub _ M (InflCtx6a.ca_CSP v - 16384) 16384); [lia | lia | lia | lia | lia | exact Sstk].
      - exact HA.
      - exact RV.
      - exact HCI.
      - exact ALO.
      - exact LOS.
      - exact STOP.
      - exact ECI.
      - exact ERR0.
      - exact AUW.
                                                                                               
      - exact AEF.
      - exact SCH.
      - exact ALN.
      - exact CFGB.
      - unfold ABase.AREQMAX.
        assert (2 ^ is_wbits s <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in *. lia.
      - exact RLO.
      - exists pS, AS, kS. split; [exact INS | lia].
      - subst dcb. apply InflA_UwB.cells1_bytes_at; [lia | lia | lia |].
        intros i Hi. specialize (Mout (ir_put r - copy + i) ltac:(lia)).
        replace (InflCtx6a.ca_P0 v + ir_put r - copy + 1 * i) with (InflCtx6a.ca_P0 v + 1 * (ir_put r - copy + i)) by lia.
        exact Mout.
      - subst dcb. rewrite InflA_UwB.fbytes_length. lia.
      - lia.
      - exact HPR.
      - intros Hc. assert (HNO : 0 < InflCtx6a.ca_NO v) by lia.
        destruct (BP HNO) as (bP & INP & BP1 & BP2).
        split; [| pose proof (InflCtx6a.ia_d_SP v C HNO) as D; unfold SymAux.sep in D; lia].
        destruct bP as [[pP | cP] AP0 kP]; cbn [ABase.ab_addr ABase.ab_size] in BP1, BP2.
        + left. exists pP, AP0, kP. split; [exact INP | lia].
        +                                                                       
          right. pose proof (FAL _ _ _ _ _ _ _ _ HA INP) as (FA64 & FK64).
          pose proof (InflCtx6a.la_awin _ _ _ HM) as (_ & _ & APm).
          split; [exists cP, AP0, kP; split; [exact INP|]; split; [lia|]; split; [lia|]; split; [exact FA64| exact FK64]|].
          split; [eapply A_uwbodyF.shz_sub; [exact (Sp HNO) | lia | lia | exact Hc | lia]|].
          split; [eapply A_uwbodyF.asan_win_sub; [exact (APm HNO) | lia | lia | lia]|].
          exact (HWS Hc). }
                                                                
    intros a d1 st1 RNG1 ms1 POST. cbv beta.
    unfold ZcUwhookA.uw_hook_postZA in POST. cbv beta iota in POST.
    destruct POST as (LE & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & nb & NL & ED & HA'
                      & EPS & AEF' & MI' & RT' & ST' & SSZ' & ERR' & FR' & OUT).
    unfold Callee6a.AM_STK in FR', SSZ'.
                                               
    assert (FRU : forall a0, 0 <= a0 < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LB (InflCtx6a.ca_CSP v) a0 ->
              ~ ZcHkStmtIA.zcXA a0 -> ~ (InflCtx6a.ca_S v + 68 <= a0 < InflCtx6a.ca_S v + 96) ->
              ~ (shadow_of (InflCtx6a.ca_CSP v - 16384) <= a0 < shadow_of (InflCtx6a.ca_CSP v)) ->
              A_infwUwc.eqonUA M m' a0).
    { intros a0 Ha Hc Hx Hs Hsh. apply (FR' a0 Ha Hc Hx Hs). intros Hr. apply Hsh. clear - Hr CC1 CC2.
      unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      Z.to_euclidean_division_equations. lia. }
    assert (FRP : forall a0, 0 <= a0 < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LB (InflCtx6a.ca_CSP v) a0 ->
              ~ ZcHkStmtIA.zcXA a0 -> ~ (InflCtx6a.ca_S v + 68 <= a0 < InflCtx6a.ca_S v + 96) ->
              ~ (shadow_of (InflCtx6a.ca_CSP v - 112 - Callee6a.AM_STK) <= a0 < shadow_of (InflCtx6a.ca_CSP v - 112)) ->
              m' (Mem.wa a0) = M (Mem.wa a0)).
    { intros a0 Ha Hc Hx Hs He. unfold Callee6a.AM_STK in He. exact (proj1 (FR' a0 Ha Hc Hx Hs He)). }
                                                                                                                  
                                                                                                    
    assert (SHK : forall c A k x, In (ABase.mkABlock (ABase.ABFake c) A k) LB -> A <= x < A + k ->
              ~ (InflCtx6a.ca_CSP v - 16384 <= x < InflCtx6a.ca_CSP v) -> A_infwUwc.eqonUA M m' (shadow_of x)).
    { intros cK AK kK x INk Hx Hcs.
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INk) as (KB1 & _ & KB2).
      cbn [ABase.ab_addr ABase.ab_size] in KB1, KB2. unfold ABase.AIMG_HI in KB1.
      assert (XS : SHB <= shadow_of x < HIGHMEM_LO).
      { apply (ZcUwKitA.sh_lowZ x 1 (shadow_of x)); [lia | lia | lia |].
        rewrite ZcUwKitA.nshz_eqZ by lia. Z.to_euclidean_division_equations; lia. }
      apply FRU.
      - unfold SHB, HIGHMEM_LO in XS. lia.
      - exact (ZcUwKitA.fk_sh_client1Z CI LB _ cK AK kK x INk Hx).
      - intros HX. apply ZcUwKitA.zcXA_imgZ in HX.
        assert (IHB : AddrAU.img_hi <= 2147450880) by (vm_compute; discriminate). unfold SHB in XS. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in Am_S. unfold SHB, HIGHMEM_LO in XS. lia.
      - rewrite !ShadowSym.shadow_of_div. change (2 ^ 3) with 8. clear - Hcs Hx KB2 ALO LOC CC1 CC2 AH.
        Z.to_euclidean_division_equations; lia. }
    assert (ZSH' : shz0 Segs6a.s6a_segs m' (InflCtx6a.ca_ZP v) 112).
    { destruct bZ as [[pZ | cZ] AZ kZ]; cbn [ABase.ab_addr ABase.ab_size] in BZ1, BZ2.
      - eapply (A_uwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_ZP v) 112 HA' (in_or_app _ _ _ (or_intror INZ)));
          [lia | lia | exact CZ3 | reflexivity | lia].
      - unfold shz0 in *. eapply A_uwhookA.u8ro_eqonU; [exact Sz|]. rewrite repeat_length. intros y Ha.
        pose proof (ZcUwKitA.nshz_eqZ (InflCtx6a.ca_ZP v) 112 ltac:(lia)) as NZ. rewrite NZ in Ha.
        rewrite ShadowSym.shadow_of_div in Ha. change (2 ^ 3) with 8 in Ha.
        assert (XE : shadow_of (8 * (y - 2147450880)) = y)
          by (rewrite ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
        assert (XB : InflCtx6a.ca_ZP v <= 8 * (y - 2147450880) + 7 /\ 8 * (y - 2147450880) < InflCtx6a.ca_ZP v + 112)
          by (Z.to_euclidean_division_equations; lia).
        destruct (Z_le_gt_dec (InflCtx6a.ca_ZP v) (8 * (y - 2147450880))) as [GE|LT].
        + assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= 8 * (y - 2147450880) < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSZ (8 * (y - 2147450880)) ltac:(lia)) ltac:(lia))).
          rewrite <- XE. exact (proj1 (SHK cZ AZ kZ (8 * (y - 2147450880)) INZ ltac:(lia) NCS)).
        + assert (XE2 : shadow_of (InflCtx6a.ca_ZP v) = y)
            by (rewrite ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
          assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= InflCtx6a.ca_ZP v < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSZ (InflCtx6a.ca_ZP v) ltac:(lia)) ltac:(lia))).
          rewrite <- XE2. exact (proj1 (SHK cZ AZ kZ (InflCtx6a.ca_ZP v) INZ ltac:(lia) NCS)). }
    pose proof (InflCtx6a.ia_d_sP v C) as DSP. unfold InflCtx6a.IA_CSTK in DSP.
    assert (PSH' : 0 < InflCtx6a.ca_NO v -> shz Segs6a.s6a_segs m' (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v)).
    { intros HNO. destruct (BP HNO) as ([[pP | cP] AP0 kP] & INP & BP1 & BP2);
        cbn [ABase.ab_addr ABase.ab_size] in BP1, BP2.
      - eapply (A_uwhookA.shz_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) HA'
                  (in_or_app _ _ _ (or_intror INP))); [lia | lia | lia].
      - apply (ZcUwKitA.shz_keepZ M m' (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) ltac:(lia) HNO (Sp HNO)). intros y Ha.
        pose proof (ZcUwKitA.nshz_eqZ (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) HNO) as NP. rewrite NP in Ha.
        rewrite ShadowSym.shadow_of_div in Ha. change (2 ^ 3) with 8 in Ha.
        destruct (Z_le_gt_dec (InflCtx6a.ca_P0 v) (8 * (y - 2147450880))) as [GE|LT].
        + assert (XE : shadow_of (8 * (y - 2147450880)) = y)
            by (rewrite ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
          assert (XR : InflCtx6a.ca_P0 v <= 8 * (y - 2147450880) < InflCtx6a.ca_P0 v + InflCtx6a.ca_NO v)
            by (Z.to_euclidean_division_equations; lia).
          assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= 8 * (y - 2147450880) < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSP _ XR) ltac:(lia))).
          rewrite <- XE. exact (SHK cP AP0 kP (8 * (y - 2147450880)) INP ltac:(lia) NCS).
        + assert (XE2 : shadow_of (InflCtx6a.ca_P0 v) = y)
            by (rewrite ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
          assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= InflCtx6a.ca_P0 v < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSP (InflCtx6a.ca_P0 v) ltac:(lia)) ltac:(lia))).
          rewrite <- XE2. exact (SHK cP AP0 kP (InflCtx6a.ca_P0 v) INP ltac:(lia) NCS). }
    assert (PAW' : 0 < InflCtx6a.ca_NO v -> Callee6a.asan_win m' (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v)).
    { intros HNO. destruct (BP HNO) as ([[pP | cP] AP0 kP] & INP & BP1 & BP2);
        cbn [ABase.ab_addr ABase.ab_size] in BP1, BP2.
      - eapply (A_uwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) HA'
                  (in_or_app _ _ _ (or_intror INP))); [lia | lia | lia].
      - pose proof (FAL _ _ _ _ _ _ _ _ HA INP) as (FA64 & FK64).
        pose proof (InflCtx6a.la_awin _ _ _ HM) as (_ & _ & APm).
        pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INP) as (KB1 & _ & KB2).
        cbn [ABase.ab_addr ABase.ab_size] in KB1, KB2. unfold ABase.AIMG_HI in KB1.
        apply (ZcUwKitA.asan_win_keep_fkZ M m' CI LB (InflCtx6a.ca_CSP v) cP AP0 kP (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v)
                 INP FA64 FK64 BP1 BP2 HNO ltac:(lia) ltac:(lia) (APm HNO)).
        intros x Hx. exact (SHK cP AP0 kP x INP Hx ltac:(clear - Hx KB2 ALO LOC; lia)). }
    destruct a as [[b g]|].
    -                   
      destruct OUT as (Eb & p & A0 & wh' & wn' & body & bs' & Enb & ENL & UO & EMS & SC' & BODY).
      subst nb NL ms1.
      set (ws := 2 ^ is_wbits s) in *.
      set (s'' := HarnessFacts.uw_core (A_uwGDm.uw_twinA s b g body) (ic_outbuf c) (ir_put r) copy).
      assert (WSR : 256 <= ws <= 32768 /\ ws mod 8 = 0).
      { subst ws. split.
        - split; [replace 256 with (2 ^ 8) by reflexivity | replace 32768 with (2 ^ 15) by reflexivity];
            apply Z.pow_le_mono_r; lia.
        - replace (is_wbits s) with (3 + (is_wbits s - 3)) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
          rewrite Z.mul_comm. apply Z.mod_mul. lia. }
                             
      assert (INN : In (HB p A0 (req_zc ws 1)) ([HB p A0 (req_zc ws 1)] ++ LB)) by (left; reflexivity).
      pose proof (A_uwhookA.blk_boundsU AI _ _ _ _ _ _ _ _ HA' INN) as (NK1 & NM16 & NIMG & NTOP & NBK & NRNG).
      unfold ABase.AIMG_HI in NIMG.
      pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA' INN) as (_ & _ & _ & NSHR & _ & NWR & _).
      assert (NND : ~ In (HB p A0 (req_zc ws 1)) LB).
      { pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA') as ND. cbn [app] in ND. inversion ND; assumption. }
      assert (DJ : forall b0, In b0 LB -> ABase.ab_addr b0 + ABase.ab_size b0 <= A0 \/ A0 + req_zc ws 1 <= ABase.ab_addr b0).
      { intros b0 Hb0. assert (NE : HB p A0 (req_zc ws 1) <> b0) by (intros E; subst b0; exact (NND Hb0)).
        pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA' INN (in_or_app _ _ _ (or_intror Hb0)) NE) as D.
        cbn [ABase.ab_addr ABase.ab_size] in D. clear - D. lia. }
      rewrite (ZcHookA.zc_reqA ws 1 ltac:(lia) ltac:(lia) ltac:(lia)) in *. rewrite Z.mul_1_r in *. clear HPC.
      pose proof BI as (pI & AI0 & kI & INI & BI1 & BI2).
                                                        
      assert (LBS : length bs' = Z.to_nat ws) by exact (InflA_UwB.CB_length _ _ _ _ BODY).
      assert (LDC : length dcb = Z.to_nat copy) by (subst dcb; rewrite InflA_UwB.fbytes_length; reflexivity).
      assert (HL : copy < ws -> length body = Z.to_nat ws)
        by (intros Hc; exact (uw_out_body_lenA _ _ _ _ _ _ _ _ _ UO ltac:(lia) LDC LBS)).
      pose proof (A_uwGDm.uw_out_twinA s b g body (ic_outbuf c) (ir_put r) copy WD Hw ltac:(lia) ltac:(lia) HL) as UT.
      rewrite Hws, Hwh, Hwn in UT. fold ws in UT. change (A_updwinStmt.uw_out (is_wbits s) 0 0 0 copy body dcb
        = (is_whave s'', is_wnext s'', InflA_UwB.fbytes (arr_get (is_window s'')) ws)) in UT.
      rewrite UO in UT. injection UT as Ewh Ewn Ebs.
      pose proof (uw_out_rangeA _ _ _ _ _ _ _ _ _ UO ltac:(lia)) as (RH & RN). fold ws in RH, RN.
      assert (EWS : is_wsize s'' = ws) by (apply uw_core_wsizeA; cbn; lia).
      pose proof (uw_core_tablesA (A_uwGDm.uw_twinA s b g body) (ic_outbuf c) (ir_put r) copy) as (Elens & Ework & Ecodes).
                                          
                                                                                        
      pose proof (InflA_UwB.uw_cells_to m' (InflCtx6a.ca_S v) _ _ _ _ _ (proj1 SC') (proj2 SC'))
        as (G56 & G60 & G64 & G68 & G72).
      rewrite !MState.unsigned_lit in G56, G60, G64, G68, G72 by lia.
                                  
      assert (GSH : shz psegs m' A0 ws).
      { eapply (A_uwhookA.shz_blkU AI _ _ _ _ _ _ _ _ A0 ws HA' INN); lia. }
      assert (GAW : Callee6a.asan_win m' A0 ws).
      { eapply (A_uwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ A0 ws HA' INN); lia. }
      assert (GAM : amem_rng A0 ws) by (destruct GAW as (GA & _); unfold amem_rng in *; lia).
      assert (GMP : MemRel.mapped m' A0 ws) by (eapply A_uwGDA.mapped_of_wrA; [exact NWR | lia | lia | lia]).
      assert (GCW : MemRel.cells Segs6a.s6a_segs m' A0 1 1 ws (arr_get (is_window s''))).
      { apply InflA_UwB.bytes_at_cells1; [lia|]. rewrite <- Ebs. exact (InflA_UwB.CB_bytes_at _ _ _ _ BODY). }
      apply (K (Some (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) (ic_outbuf c) (ir_put r) copy)) d1 st1 RNG1 m'
               t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 _ _ LE ED HA' EPS AEF' MI' RT' ST' ERR' FRU).
      exists b, p, A0, s''. split; [exact Eb|]. split; [exists (fun i => bv_unsigned (nth (Z.to_nat i) body (Z_to_bv 8 0))); unfold s''; rewrite uw_twin_freshA; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (A_uwGDm.uw_twin_seqA s b g body (ic_outbuf c) (ir_put r) copy WD Hw ltac:(lia))|].
      split.
      { assert (G1 : 0 < A0) by (clear - NIMG; lia).
        assert (G2 : A0 mod 16 = 0) by (clear - NM16; Z.to_euclidean_division_equations; lia).
        assert (G3 : 0 < ws <= 2 ^ 23) by (clear - WSR; lia).
        assert (G5 : A0 + ws < 2 ^ 63) by (clear - NTOP AH; lia).
        assert (G6 : AddrAU.img_hi <= A0) by (clear - NIMG; lia).
        assert (G8 : A0 + ws <= InflCtx6a.ca_CSP v - InflCtx6a.IA_CSTK)
          by (clear - NTOP ALO LOC; unfold InflCtx6a.IA_CSTK; lia).
        assert (G9 : InflCtx6a.ca_CSP v <= InflCtx6a.fa_ofA (InflCtx6a.ca_sp v)) by (clear - ECSP; lia).
        assert (G10 : InflCtx6a.ca_NF v + InflCtx6a.IA_NFR <= A0 \/ A0 + ws <= InflCtx6a.ca_NF v).
        { pose proof (DJ _ INF) as DJF. cbn [ABase.ab_addr ABase.ab_size] in DJF.
          unfold AFake_iface.fk_fsize in DJF. change (2 ^ (6 + 0)) with 64 in DJF.
          clear - DJF ENF. rewrite ENF. unfold InflCtx6a.IA_NFR. lia. }
        assert (G11 : SymAux.sep (InflCtx6a.ca_ZP v) 112 A0 ws).
        { pose proof (DJ _ INZ) as DJZ. cbn [ABase.ab_addr ABase.ab_size] in DJZ.
          clear - DJZ BZ1 BZ2. unfold SymAux.sep. lia. }
        assert (G12 : SymAux.sep (InflCtx6a.ca_S v) 7176 A0 ws).
        { pose proof (DJ _ INS) as DJS. cbn [ABase.ab_addr ABase.ab_size] in DJS.
          clear - DJS BS1 BS2. unfold SymAux.sep. lia. }
        assert (G13 : 0 < InflCtx6a.ca_NI v -> SymAux.sep (InflCtx6a.ca_I0 v) (InflCtx6a.ca_NI v) A0 ws).
        { intros _. pose proof (DJ _ INI) as DJI. cbn [ABase.ab_addr ABase.ab_size] in DJI.
          clear - DJI BI1 BI2. unfold SymAux.sep. lia. }
        assert (G14 : 0 < InflCtx6a.ca_NO v -> SymAux.sep (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) A0 ws).
        { intros Hn. destruct (BP Hn) as (bP & INP & BP1 & BP2). pose proof (DJ _ INP) as DJP.
          cbn [ABase.ab_addr ABase.ab_size] in DJP. clear - DJP BP1 BP2. unfold SymAux.sep. lia. }
        exact (A_uwGDA.ictx_winA v A0 ws C HWB HWN G1 G2 G3 (proj2 WSR) G5 G6 GAM G8 G9 G10 G11 G12 G13 G14). }
      split.
      { apply (A_uwGDA.iafp_winA v A0 ws RNG RNG1 FP LE); [eapply rng_sub; [exact NRNG | lia | lia]|].
        rewrite InflMemS6a.nshz8S by (clear - NM16 NIMG WSR; Z.to_euclidean_division_equations; lia).
        unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in NSHR.
        eapply rng_sub; [exact NSHR | |]; clear - NM16 NIMG WSR; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia. }
      eapply (ZcUwGDAA.lmemA_hookZA AI ACI_INF v LB [HB p A0 ws] L RNG1 (psa_m st1) M m' lo s s'' c r A0 ws
                ws wh' wn' C HM Hput HA' FRP MI' RT' ST' SSZ' ECSP ALO LOC ENF INF BS BZ BI BP ZSH' PSH' PAW' Elens Ework Ecodes HWB
                G56 G60 G64 G68 G72).
      + subst s''. rewrite uw_core_islA. rewrite EWS, <- Ewh, <- Ewn. reflexivity.
      + intros _. exact GCW.
      + intros _. exact GSH.
      + intros _. exact GAW.
      + intros _. exact GMP.
    -                    
      destruct OUT as (Enb & ENL & EMS & SC'). subst nb NL ms1.
      apply (K None d1 st1 RNG1 m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 [] [] LE ED HA' EPS AEF' MI' RT' ST' ERR' FRU).
      split; [reflexivity|]. split; [reflexivity|].
      pose proof (A_uwLmA.vwinA_id v) as EV. rewrite <- EV.
      pose proof (InflA_UwB.uw_cells_to m' (InflCtx6a.ca_S v) _ _ _ _ _ (proj1 SC') (proj2 SC'))
        as (D56 & D60 & D64 & D68 & D72).
      rewrite !MState.unsigned_lit in D56, D60, D64, D68, D72 by lia.
      eapply (ZcUwGDAA.lmemA_hookZA AI ACI_INF v LB [] L RNG1 (psa_m st1) M m' lo s s c r (InflCtx6a.ca_WB v)
                (InflCtx6a.ca_WN v) 0 0 0 C HM Hput HA' FRP MI' RT' ST' SSZ' ECSP ALO LOC ENF INF BS BZ BI BP ZSH' PSH' PAW'
                eq_refl eq_refl eq_refl HWB D56 D60 D64 D68).
      + rewrite HWB. exact D72.
      + clear - Hws Hwh Hwn. destruct s; cbn in *; subst; reflexivity.
      + intros H. exfalso. exact (H HWN).
      + intros H. exfalso. lia.
      + intros H. exfalso. lia.
      + intros H. exfalso. exact (H HWN).
  Qed.
End UwcZ.
